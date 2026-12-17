"""Check recovery REST authentication with synthetic responses and no network."""
import email.message
import io
import json
import os
import pathlib
import sys
import unittest
import urllib.request
import urllib.response
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import pull

TOKEN = "synthetic-rest-token"
CREDS = {"commission": "CE-36", "participant_id": "fixture"}


class RESTFixture(urllib.request.BaseHandler):
    handler_order = 100

    def __init__(self, status=200, body=None, location=None):
        self.status = status
        self.body = body if body is not None else {"ok": True, "result": {"head": "fixture"}}
        self.location = location
        self.requests = []

    def http_open(self, req):
        self.requests.append(req)
        headers = email.message.Message()
        if self.location:
            headers["Location"] = self.location
        raw = json.dumps(self.body).encode()
        response = urllib.response.addinfourl(io.BytesIO(raw), headers, req.full_url, self.status)
        response.msg = "synthetic response"
        return response

    https_open = http_open


class Authentication(unittest.TestCase):
    def setUp(self):
        self.env = patch.dict(os.environ, {"CASCADE_LAB_URL": "https://api.cascadelab.dev/",
                                         "CASCADE_LAB_TOKEN": TOKEN}, clear=True)
        self.env.start()
        self.addCleanup(self.env.stop)
        network = patch("socket.create_connection", side_effect=AssertionError("test tried to use the network"))
        network.start()
        self.addCleanup(network.stop)

    def lab(self, fixture, api=None):
        lab = pull.Lab(api=api, pause=lambda seconds: None, **CREDS)
        lab._opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), pull.NoRedirect(), fixture)
        return lab

    def test_direct_request_uses_the_normal_session_token(self):
        fixture = RESTFixture()
        lab = self.lab(fixture)
        result = lab.call("research_view", {"name": "register"})
        self.assertEqual(result, {"head": "fixture"})
        req, = fixture.requests
        self.assertEqual(req.full_url, pull.API + "/research_view")
        self.assertEqual(req.get_method(), "POST")
        self.assertEqual(req.get_header("Authorization"), "Bearer " + TOKEN)
        self.assertEqual(json.loads(req.data), {"name": "register", **CREDS})

    def test_proxy_and_lookalike_host_do_not_receive_session_token(self):
        os.environ["CASCADE_LAB_API"] = "http://127.0.0.1:9999/proxy/"
        for url in (None, "https://api.cascadelab.dev.evil.invalid/api/v1",
                    "http://api.cascadelab.dev/api/v1", "https://api.cascadelab.dev:444/api/v1"):
            with self.subTest(url=url):
                fixture = RESTFixture()
                lab = self.lab(fixture, url)
                self.assertEqual(lab.call("research_status"), {"head": "fixture"})
                req, = fixture.requests
                self.assertIsNone(req.get_header("Authorization"))
                self.assertEqual(req.full_url, (url or "http://127.0.0.1:9999/proxy") + "/research_status")

    def test_direct_redirects_are_refused_without_another_request(self):
        for target in ("https://other.invalid/api/v1/status", "/api/v1/ws_list"):
            with self.subTest(target=target):
                fixture = RESTFixture(302, {"error": TOKEN}, target)
                lab = self.lab(fixture)
                with self.assertRaisesRegex(pull.LabError, "REST redirect refused") as error:
                    lab.call("status")
                self.assertEqual(error.exception.status, 302)
                self.assertEqual(len(fixture.requests), 1)

    def test_credential_injecting_proxy_can_acquire_without_a_session_token(self):
        os.environ.pop("CASCADE_LAB_TOKEN")
        fixture = RESTFixture()
        self.assertEqual(self.lab(fixture).call("status"), {"head": "fixture"})
        self.assertIsNone(fixture.requests[0].get_header("Authorization"))
        with patch("urllib.request.build_opener") as opener:
            pull.Lab(**CREDS)
        handlers = opener.call_args.args
        self.assertTrue(all(not isinstance(handler, urllib.request.ProxyHandler) for handler in handlers))

    def test_malformed_token_is_reported_without_echo(self):
        os.environ["CASCADE_LAB_TOKEN"] = TOKEN + "\n"
        with self.assertRaisesRegex(ValueError, "not a valid bearer token") as error:
            pull.Lab(**CREDS)
        self.assertNotIn(TOKEN, str(error.exception))
        # An existing authentication proxy can run with no session token at all.
        os.environ.pop("CASCADE_LAB_TOKEN")
        fixture = RESTFixture()
        self.assertEqual(self.lab(fixture, "https://proxy.invalid/api").call("status"), {"head": "fixture"})

    def test_credential_bearing_url_is_rejected_and_errors_are_redacted(self):
        for url in (f"https://user:{TOKEN}@api.cascadelab.dev/api/v1",
                    f"https://api.cascadelab.dev/api/v1?key={TOKEN}"):
            with self.assertRaises(ValueError) as error:
                self.lab(RESTFixture(), url)
            self.assertNotIn(TOKEN, str(error.exception))
        for status in (401, 403):
            with self.assertRaises(pull.LabError) as error:
                self.lab(RESTFixture(status, {"ok": False, "error": f"refused {TOKEN}"})).call("status")
            self.assertEqual(error.exception.status, status)
            self.assertNotIn(TOKEN, str(error.exception))


if __name__ == "__main__":
    unittest.main()
