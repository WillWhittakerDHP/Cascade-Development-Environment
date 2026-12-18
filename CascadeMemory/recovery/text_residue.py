"""Text stage (CE-35), historical residue: where a record still names a Book, a commission, a register version, a
former id, a migration step or a machine, and what that reference is doing there.

Every occurrence gets a family (which kind of marker), a location (title, heading, body, concepts, relation note,
version field, former id, revision note, citation) and a role, decided by fixed rules and never by a model:

  structural    it is in a title, a heading or a concept label
  identifier    it is part of a formal name, a file path, a URL or a stored pin: kept as it is; a rename is the
                names stage's question, not a removal
  provenance    it sits on a source line, in a sources section, in the migration tail, in an attribution or in
                audit metadata: belongs in recovery evidence
  mathematical  the sentence uses it in place of a condition, result, definition or example ("as in B3-A06",
                "Book I's theorem", "under Gen 9 assumptions"): the mathematics has to be written out
  unclassified  no rule decided

Standard library only."""
import json
import re

import text_md as md

ROLES = ("mathematical", "provenance", "structural", "identifier", "unclassified")
ROMAN = r"(?:IV|I{1,3}|V)"
AGENT = (r"(?:critic|librarian|archivist|formalizer|formaliser|banker|investigator|lexicographer|engineer|examiner|"
         r"reader|specialist|steward|advisor|adviser|lead|synthesizer|consolidator|explorer|mathematician|reviewer|"
         r"prover|scout|auditor|surveyor|editor|companion|analyst|historian|curator|referee|challenger|writer|"
         r"cartographer|teacher|tutor|skeptic|sceptic)")
REPO_DIRS = (r"(?:COMMISSIONS|RECOVERIES|RESEARCH|Research|REGISTER|REGISTERS|DETACHED|LEAN|CascadeLab|"
             r"CascadeServer|CascadeMemory|CascadeLibrary|GUIDANCE|commissions|sources|research|scripts|docs)")

# family, named in design §12, [(pattern name, regex)]. Order is priority when two matches cover the same text.
FAMILIES = [
    ("source-location", False, [
        ("repository-url", r"https?://(?:github\.com|raw\.githubusercontent\.com)/[^\s<>\])]+"),
        ("repository-path", r"(?<![\w/.-])" + REPO_DIRS + r"/[\w.+-]+(?:/[\w.+-]+)*"),
        ("branch-at-commit", r"(?<![\w/.-])[a-z][\w.-]*/[\w./-]+\s?@\s?[0-9a-f]{7,40}\b"),
    ]),
    ("machine", True, [
        ("absolute-path", r"(?<![\w/.:-])/(?:Users|home|root|srv|var|opt|tmp|mnt|private|Volumes|etc|usr|workspace|"
                          r"workspaces|data)/[^\s`)\]>,;]+"),
        ("home-path", r"(?<![\w/.-])~/[^\s`)\]>,;]+"),
        ("windows-path", r"\b[A-Z]:\\[^\s`)\]>,;]+"),
        ("named-machine", r"\b(?:Owner|Will)['’]s\s+(?:Mac|MacBook|laptop|machine|computer|desktop|disk|folder|"
                          r"Gen\s?9\s+folder)\b"),
        ("hostname", r"\b(?:localhost|[\w-]+\.local|(?:[\w-]+\.)*cascadelab\.dev|[\w-]+\.internal)\b(?::\d+)?"),
        ("archive-file", r"\b[\w.-]+\.(?:zip|tar\.gz|tgz|tar)\b"),
    ]),
    ("migration", True, [
        ("migrated-from", r"\bMigrated from the earlier register\b|\bmigrated from\b"),
        ("migration-note", r"\bMigration[- ]note\b"),
        ("origin-line", r"(?:^|(?<=\n))\s*(?:[-*]\s+)?\**Origin\**\s*:"),
        ("aliases-line", r"(?:^|(?<=\n))\s*\**Aliases\**\s*:"),
        ("sources-recorded", r"\bSources recorded there\b"),
        ("recovery-evidence", r"\bRecovery evidence\b"),
        ("original-row", r"\bOriginal row\b"),
        ("carried-from", r"\bcarried from\b[^.]{0,40}\bregister\b"),
        ("source-ids", r"\bSource IDs \(as given\)"),
        ("historical-origin", r"\bHistorical (?:origin|source)\b"),
        ("not-a-new-result", r"\bNot a new result\b"),
        ("evidence-not-copied", r"\bis not copied; read it in the original\b"),
        ("standing-line", r"\bnothing here is a new result\b"),
        ("reconciliation-note", r"\bReconciliation \(CL-\d+\)"),
        ("recovery-note", r"\bDerived during the retrospective recovery\b|"
                          r"\bOriginal Phase A investigation or fresh-context criticism\b"),
        ("earlier-register", r"\b(?:earlier|old|former|previous|detached(?: working)?)\s+register\b"),
    ]),
    ("alias", True, [
        ("register-file-id", r"\bR-20\d{6}-[a-z0-9]+(?:-[a-z0-9]+)*(?:\.md)?"),
        ("dated-id", r"(?<![\w/-])20\d\d-\d\d-\d\d-[a-z0-9]+(?:-[a-z0-9]+)*"),
        ("alias-code", r"\b(?:Gen9|Book" + ROMAN + r"|N|CL-\d+|B\d-[A-Z]\d+):[\w.§′'-]+(?::[\w.§′'-]+)*"),
    ]),
    ("commission-old", True, [
        ("book-commission", r"\bB[1-4]-[A-Z]\d{1,2}[a-z]?(?![\w])"),
        ("book-commission-open", r"\bB[1-4]-[A-Z]\dx\b|\bA\dx\b"),
        ("compact", r"(?<![A-Za-z0-9])B[1-4][AB]\d{2}(?![0-9])"),
        ("checkpoint", r"\bCP-?\d{1,2}\b(?!-)|\bRCD-[A-Z]\d+\b"),
        ("bare-book-code", r"(?:(?<=\brow\s)|(?<=\brows\s)|(?<=\bentry\s)|(?<=\bcommission\s)|(?<=\bFO\s)|"
                           r"(?<=\blive\s)|(?<=\bregister\s)|(?<=\bphase\s))B[1-4]\b(?![-.′'’(])|"
                           r"\bB[1-4]\b(?=\s+(?:row|entry|commission|return|lead|critic|work|phase)\b)"),
    ]),
    ("rr", True, [
        ("rr-code", r"\bRR-?\d{1,3}\b"),
        ("rr-word", r"\b(?:register|reconciliation) recover(?:y|ies)\b"),
    ]),
    ("gen9", True, [
        ("g9r", r"\bG9R(?:-[A-Z]{1,2}-\d+)?\b"),
        ("gen-9", r"\bGen(?:eration)?[ -]?9\b|\bGen9\b"),
        ("generation", r"\bGen(?:eration)?[ -]\d+\b|\b[Gg]eneration (?:label|number)s?\b"),
        ("g9", r"(?<![\w])[Gg]9(?![\w])"),
    ]),
    ("version", True, [
        ("version-n", r"\b[Vv]ersion\s+N\b"),
        ("n-revision", r"\bN-r\d\b"),
        ("version-number", r"\bVersion\s+\d+(?:\.\d+)*\b"),
        ("register-version", r"\b[Rr]egister\s+v\.?\s?\d+\b|\bv\.?\s?\d+\s+register\b|\brevision\s+\d+\b"),
        ("bare-n", r"\b(?:original|pre-|post-|pinned)\s?N\b(?!-)|\bN['’]s\b|"
                   r"\bN\s+(?:return|candidate|report|live|register|lock|account|vocabulary|baseline|release|"
                   r"declarations?|definitions?|proposal|prose|text|era|foundation|kernel|primitives?)\b|"
                   r"\b(?:over|against)\s+N(?=\s*[.,;:)]|\s+\(|\s*$)"),
    ]),
    ("book", True, [
        ("book-range", r"\bBooks\s+" + ROMAN + r"\s?[–—-]\s?" + ROMAN + r"\b"),
        ("book-roman", r"\bBooks?\s+" + ROMAN + r"[AB]?\b"),
        ("book-compact", r"\bBook" + ROMAN + r"[AB]?\b"),
        ("book-number", r"\bBook\s+[1-4]\b"),
        ("book-word", r"\bcross-book\b|\b(?:earlier|later|previous|next)\s+Books?\b|\bbook[- ](?:iv|i{1,3})\b|"
                      r"\bthe\s+Books?\b(?!\s+(?:I|V|\d|of\b))"),
    ]),
    ("commission-new", False, [
        ("phase-commission", r"(?<![A-Za-z0-9])[ABC]\d{3}(?![0-9])"),
        ("engineering-commission", r"\bCE-?\d{1,3}\b|\bCL-\d{1,3}\b|\bCT-\d{1,3}\b"),
    ]),
    ("register-row", False, [
        ("preparation-row", r"\bPA-[A-Z]\d{2}\b"),
        ("obligation-row", r"\bOC[-.]\d{1,2}\b"),
        ("library-row", r"\bL-[A-Z]\d{1,2}\b"),
    ]),
    ("phase-label", False, [
        ("assembly", r"\b(?:First|Second|Third|Fourth|Fifth)\s+Assembly\b|"
                     r"\b(?:first|second|third|fourth)\s+assembly\b"),
        ("phase", r"\b(?:pre-|post-)?Phase[- ][A-Z]\b"),
        ("stage", r"\bStage\s+" + ROMAN + r"\b"),
    ]),
    ("participant", False, [
        ("agent-role", r"(?i:\b(?:[ABC]\d{3}|RR-?\d+|CE-?\d+)[- ])?(?i:\b" + AGENT + r")-\d{1,2}\b"),
        ("owner-direction", r"\bOwner (?:direction|ruling|decision)\b"),
    ]),
    ("return-ref", False, [
        ("return", r"\breturns?\s+\d{3}(?:-[a-z0-9]+(?:-[a-z0-9]+)*)?(?:(?:,|\s+and)\s+\d{3})*"),
        ("review", r"\breviews?\s+\d{3}(?:-[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*)?"),
        ("return-file", r"\b\d{3}-(?:[A-Z]{1,2}-?\d+-)?(?i:" + AGENT + r")-[a-z0-9]+(?:-[a-z0-9]+)*"),
    ]),
    ("pr-issue", False, [
        ("pull-request", r"\bPR\s?#\d+\b|\bpull request\s+#?\d+\b"),
        ("issue", r"\bissues?\s+#?\d+\b|(?<=\bfixed in\s)#\d{2,4}\b|(?<=\bsee\s)#\d{2,4}\b"),
    ]),
]
FAMILY_ORDER = [f for f, _, _ in FAMILIES]
NAMED = {f for f, named, _ in FAMILIES if named}
COMPILED = [(fam, pat, re.compile(rx)) for fam, _, pats in FAMILIES for pat, rx in pats]
ALWAYS_IDENTIFIER = {"source-location"}
ATTRIBUTION = {"participant", "return-ref", "pr-issue"}          # an attribution is provenance whatever follows it
LOCATION = {"machine"}                                           # so is a place on somebody's machine
LOW_CONFIDENCE = {("commission-old", "bare-book-code"), ("version", "bare-n"), ("gen9", "g9"),
                  ("commission-old", "checkpoint"), ("version", "register-version"), ("pr-issue", "issue")}

# identifiers of things that are current and are not residue: seen, counted, left alone
CURRENT_IDS = [
    ("case", re.compile(r"\bCP\d{2}-[A-Z0-9]{1,3}-\d{3}\b")),
    ("bank-draw", re.compile(r"\bCB-\d{8}-[0-9a-f]{4,}\b")),
    ("library-bridge", re.compile(r"\bBRG-\d{3,5}\b")),
    ("library-source", re.compile(r"\bSRC-\d{3,5}\b")),
    ("library-card", re.compile(r"\bCARD-\d{3,5}\b")),
    ("library-question", re.compile(r"\bOQ-\d{3,5}\b")),
    ("digest-name", re.compile(r"\bSHA-?(?:256|1|512)\b")),
    ("release", re.compile(r"\b\d+\.\d+\.\d+(?:\+lean\d[\w.-]*)?\b")),
]
LOOKALIKE = re.compile(r"(?<![\w.`/-])(?:[A-Z]{1,5}\d{0,4}(?:-[A-Z0-9][A-Za-z0-9]{0,5}){1,3}|[A-Z]{1,4}\d{1,4}[a-z′]?)"
                       r"(?![\w/-]|\.\w)")

MATH_NOUN = (r"(?:notions?|definitions?|senses?|assumptions?|hypothes[ie]s|conditions?|theorems?|lemmas?|results?|"
             r"criteri(?:on|a)|constructions?|examples?|counterexamples?|accounts?|primitives?|vocabular(?:y|ies)|"
             r"terms?|terminology|interfaces?|settings?|frameworks?|language|formats?|readings?|laws?|rules?|"
             r"predicates?|questions?|claims?|proofs?|arguments?|statements?|models?|semantics|structures?|"
             r"concepts?|distinctions?|analog(?:y|ue)s?|parenthetical|sentence|proposals?|obligations?|objections?|"
             r"characteri[sz]ations?|formulations?|treatments?|principles?|axioms?|invariants?|bounds?|polic(?:y|ies)|"
             r"converse|equivalences?|propert(?:y|ies)|relations?|carriers?|classifications?|procedures?|locality|"
             r"instances?|inputs?|witness(?:es)?|discriminators?|scope|meaning|usage|convention|encoding|"
             r"abstractions?|machinery|theory|calculus|operators?|functions?|maps?|orders?|lattices?|categor(?:y|ies)|"
             r"corollar(?:y|ies)|declarations?|forms?|obstructions?|kernels?|families|family|notation|objects?|"
             r"counterparts?|findings?|witness|versions?)")
PROV_NOUN = (r"(?:lead|critic|returns?|reviews?|reviewer|DIGEST|commissions?|work|workspaces?|"
             r"openings|recover(?:y|ies)|migration|reconciliation|re-pin|intake|folder|archives?|registers?|rows?|"
             r"phase|era|session|draft|files?|sources?|documents?|coverage|follow-up|line|lineage|sweep|audit|"
             r"closeout|close-out|report|handoff|hand-off|digest|examination|draws?|launch|brief|checkpoint|"
             r"critic['’]s|lead['’]s|final|pre-Phase-A|preparation|stabilization|manifest|log|logs|ledger|"
             r"adjudication|batch|wave|wave-\d+|arm|team|round|pass|run|probe|experiment|bank|casebook)")
MATH_VERB = (r"(?:reserves?|says?|defines?|requires?|assumes?|proves?|shows?|establish(?:es|ed)?|depends?|treats?|"
             r"uses?|calls?|distinguish(?:es|ed)?|permits?|allows?|gives?|states?|left|leaves?|omits?|lacks?|"
             r"cannot|does not|did not|has|had|holds?|fails?|identif(?:y|ies)|takes?|reads?|means?|asks?|"
             r"conflates?|separates?|restricts?|generali[sz]es?|proved|showed|defined|assumed|required|intends?|"
             r"keeps?|kept|found|finds?|introduce[sd]?|adopt(?:s|ed)?|treated|gave|called|named|supplies|supplied)")
STOP = r"(?!(?:by|of|in|to|at|on|for|with|from|and|or|is|are|was|were|that|which|as|above|below|not|but|than)\b)"
CODE_COMMISSION = {"commission-old", "commission-new", "rr"}     # a commission is a piece of work, not a text
# (cue, pattern on the text after the marker)
MATH_AFTER = [
    ("possessive", re.compile(r"^['’]s\s+(?!" + r"(?:§|\d|[A-Z]?[a-z]+-\d\b))")),
    ("names-formal-result", re.compile(r"^\s+`[^`\s]+`")),
    ("math-noun-after", re.compile(r"^\s+(?:" + STOP + r"[A-Za-z][\w/'’-]*\s+){0,2}?" + MATH_NOUN + r"\b")),
    ("math-verb-after", re.compile(r"^(?:\s*\([^)]{0,40}\))?\s+" + MATH_VERB + r"\b")),
    ("qualifies-subject", re.compile(r"^\s+(?:" + STOP + r"[a-z][\w-]*\s+){1,2}(?:is|are|was|were|has|have|do|does|"
                                     r"can|cannot|must|may|coincide|agree|differ|hold|fail)\b")),
    ("section-pointer", re.compile(r"^(?:['’]s)?\s+§\s?\d")),
]
MATH_BEFORE_ANY = re.compile(
    r"(?:\bas in|\bas at|\bas with|\bin the sense of|\bcf\.?|\bunlike|\blike|\bthan|"
    r"\bgenerali[sz]\w+|\bextend\w*|\brefin\w+|\bstrengthen\w*|\bweaken\w*|\brepair\w*|\bcorrect\w*|"
    r"\bcontradict\w*|\binstance of|\bspecial case of|\banalogue of|\bconverse of|\bobjection to|"
    r"\bcounterexample to|\b" + MATH_NOUN + r"\s+(?:of|from|in|at|over|to)|"
    r"\b(?:holds?|fails?|true|false|proved|stated|valid|sound|decidable|defined)\s+(?:in|at|for|over|under))"
    r"\s+(?:the\s+|original\s+|an?\s+|all\s+of\s+)?$", re.I)
# a Book, a version or a generation is a text with definitions: "under", "over", "within", "beyond" it are scope
MATH_BEFORE_TEXT = re.compile(r"(?:\bunder|\bper|\bfollowing|\bover|\bwithin|\bbeyond|\bopen (?:at|in)|\bin|\bat)"
                              r"\s+(?:the\s+|original\s+|an?\s+|all\s+of\s+)?$", re.I)
PROV_AFTER = re.compile(r"^(?:['’]s)?\s+(?:[A-Z][\w-]*\s+){0,2}?" + PROV_NOUN + r"\b|^(?:['’]s)?\s+(?i:" + AGENT +
                        r")(?:-\d+)?\b")
PROV_BEFORE = re.compile(r"(?:\bSource|\bSources|\bOrigin|\bProvenance|\breviewed (?:by|in|within)|"
                         r"\bproduced (?:by|in)|"
                         r"\brecorded (?:by|in)|\bfound (?:by|in)|\bcredited to|\bcredits|\bsupplied by|"
                         r"\bcarried from|\bmigrated from|\bcommission|\breturn|\breview|\bby|\bduring|\bsince|"
                         r"\bafter|\bbefore)\W*\s+(?:the\s+)?$", re.I)
PROV_BEFORE_WORK = re.compile(r"(?:\bunder|\bwithin|\boutside|\binside|\bduring|\bin|\bfor|\bfrom|\bof|\bat|\bper|"
                              r"\bfollowing|\bvia)\s+(?:the\s+)?$", re.I)
PAREN_PIN = re.compile(r"\b(?:returns?|reviews?|STANDS|NARROWED|FAILS|same commission|sha256|commit|PR|issue|"
                       r"exp:|reviewed|re-elaborated|draws?|drawn|pinned|archive|manifest|§)\b|@|\.lean\b|\.md\b|"
                       r"\b[0-9a-f]{7,40}\b", re.I)
# a line that is a source line whatever it says
PROV_LABEL = re.compile(
    r"^\W{0,4}(?:Origin|Sources?|Provenance|Recovery evidence|Aliases|Migration[- ]note|Migrated from|Lean(?: anchors?|"
    r" sources?| form)?|Evidence|Reviews?|Original row|Standing(?: in the source)?|Source IDs(?: \(as given\))?|"
    r"Historical (?:origin|source)[^:.]{0,40}|Sources recorded there|Originals|Independent (?:review|examination)|"
    r"Warrant|Pins?|Checked|Citations?|Depends on)\W{0,4}(?:[:.·]|$)", re.I)
PROV_SECTION = re.compile(r"^\W*(?:sources?|evidence|provenance|lean anchors?|lean and evidence|sources of warrant|"
                          r"evidence status|reviews?|independent (?:review|examination)|recovery evidence|"
                          r"case-?bank evidence|pins?|citations?|history|origin)\b", re.I)

HASH = re.compile(r"\b(?=[0-9a-f]*[a-f])(?=[0-9a-f]*\d)[0-9a-f]{7,64}\b")
HASH_CUT = re.compile(r"\b[0-9a-f]{4,}…[0-9a-f]{3,}\b")
DOTTED = re.compile(r"^[A-Za-z_][\w'!?₀-₉]*(?:\.[\w'!?₀-₉]+)+$")
LEANISH = re.compile(r"^[A-Za-z_][\w'!?.₀-₉]*$")
FILEISH = re.compile(r"[\w./+-]+\.(?:lean|md|txt|json|ya?ml|py|pdf|csv|zip|log|sh|html)\b")
PIN_REF = re.compile(r"\breturns?\s+\d{3}(?:-[a-z0-9-]+)?|\breviews?\s+\d{3}(?:-[\w-]+)?|\bPR\s?#\d+|\bissue\s+#?\d+|"
                     r"(?<![\w&#/])#\d{2,4}\b|§\s?[\w.]+|\bsha256\b", re.I)


def find(text):
    """Every marker in one piece of text: (start, end, family, pattern), longest first where matches overlap,
    then by family order, so one stretch of text is counted once."""
    hits = []
    for fam, pat, rx in COMPILED:
        for m in rx.finditer(text):
            a, b = m.span()
            while a < b and text[a] in " \n\t":
                a += 1
            if b > a:
                hits.append((a, b, fam, pat))
    hits.sort(key=lambda h: (-(h[1] - h[0]), FAMILY_ORDER.index(h[2]), h[0]))
    kept, taken = [], []
    for h in hits:
        if all(h[1] <= a or h[0] >= b for a, b in taken):
            kept.append(h)
            taken.append((h[0], h[1]))
    return sorted(kept)


def spans(rx, text):
    return [m.span() for m in rx.finditer(text)]


def inside(pos, end, spanlist):
    return any(a <= pos and end <= b for a, b in spanlist)


def token_around(text, a, b):
    """The run of name characters around a match: what the marker is part of."""
    stop = set(" \t\n`()[]{},;\"“”‘’<>|*")
    i, j = a, b
    while i > 0 and text[i - 1] not in stop:
        i -= 1
    while j < len(text) and text[j] not in stop:
        j += 1
    return text[i:j].strip(".:;!?'")


def container(text, a, b, urls, codes):
    """url | identifier | code | prose: is the marker part of an address or a formal name, or is it prose?"""
    if inside(a, b, urls):
        return "url"
    tok = token_around(text, a, b)
    core = text[a:b]
    if "/" in tok and tok != core and not tok.startswith(("http", "and/or")) and re.search(r"\w/\w", tok):
        return "identifier"
    if tok != core and re.fullmatch(r"[\w'.]+", tok) and (re.search(r"[A-Za-z0-9]\.[A-Za-z_]", tok) or "_" in tok):
        return "identifier"
    for ca, cb in codes:
        if ca <= a and b <= cb:
            span = text[ca + 1:cb - 1].strip()
            if " " not in span and (LEANISH.match(span) or "/" in span or FILEISH.search(span)) and span != core:
                return "identifier"
            return "code"
    return "prose"


def paren_at(sent, a, b):
    """The innermost parenthetical of the sentence that holds [a, b), or None."""
    opens = []
    for i, ch in enumerate(sent):
        if ch in "([":
            opens.append(i)
        elif ch in ")]":
            if opens:
                o = opens.pop()
                if o < a and b <= i:
                    return sent[o + 1:i]
    return None


def math_cue(before, after, family):
    for cue, rx in MATH_AFTER:
        if rx.match(after):
            return cue
    if MATH_BEFORE_ANY.search(before):
        return "math-before"
    if family not in CODE_COMMISSION and family not in ATTRIBUTION and MATH_BEFORE_TEXT.search(before):
        return "scope-before"
    return None


def prose_role(text, a, b, family, strong):
    """(role, cue, mixed) for a marker in running prose. `strong` names the reason the whole block is a source
    line, or None. A mathematical cue inside a source line is kept as `mixed`, so the line is never treated as
    removable by rule."""
    s0, s1, sent = md.sentence_at(text, a)
    before, after = text[s0:a], text[b:s1]
    if not strong and PROV_LABEL.match(sent):
        strong = "source-label"
    prov_next = bool(PROV_AFTER.match(after))
    math = None if prov_next else math_cue(before, after, family)
    if strong:
        return "provenance", strong, bool(math)
    if family in ATTRIBUTION:
        return "provenance", "attribution", bool(math)
    if family in LOCATION:
        return "provenance", "machine-location", False
    if family == "alias":
        return "unclassified", "former-id-reference", False
    if prov_next:
        return "provenance", "source-noun-after", False
    par = paren_at(text[s0:s1], a - s0, b - s0)
    if math == "section-pointer" and par is not None:
        return "provenance", "parenthetical-pin", False             # "(Book I §9.6)" is a pin, not a sentence
    if math:
        return "mathematical", math, False
    if par is not None and (PAREN_PIN.search(par) or len(md.words(par)) <= 5):
        return "provenance", "parenthetical-pin", False
    if PROV_BEFORE.search(before) or (family in CODE_COMMISSION and PROV_BEFORE_WORK.search(before)):
        return "provenance", "source-word-before", False
    return "unclassified", "no-rule", False


def pins_in(text):
    """Exact pointers a line carries: commit and digest prefixes, formal names, file names, former ids, numbered
    returns and reviews, pull requests. Returned as (kind, text) pairs, sorted."""
    out = set()
    for m in md.URL.finditer(text):
        out.add(("url", m.group(0).rstrip(").,;")))
    bare = md.URL.sub(" ", text)
    for m in HASH.finditer(bare):
        out.add(("hash", m.group(0)))
    for m in HASH_CUT.finditer(bare):
        out.add(("hash", m.group(0).split("…")[0]))
    for m in md.CODE.finditer(bare):
        span = m.group(1).strip()
        if DOTTED.match(span) or (LEANISH.match(span) and "_" in span):
            out.add(("decl", span))
        elif ":" in span and " " not in span:
            out.add(("alias", span))
    for m in FILEISH.finditer(bare):
        out.add(("file", m.group(0)))
    for fam, pat, rx in COMPILED:
        if fam == "alias":
            for m in rx.finditer(bare):
                out.add(("former-id", m.group(0)))
    for m in PIN_REF.finditer(bare):
        if m.group(0).lower() != "sha256":
            out.add(("ref", " ".join(m.group(0).split())))
    return sorted(out)


def dated(former):
    """R-20261202-slug(.md) and 2026-12-02-slug name the same former id."""
    m = re.match(r"R-(20\d\d)(\d\d)(\d\d)-(.+?)(?:\.md)?$", former)
    return f"{m.group(1)}-{m.group(2)}-{m.group(3)}-{m.group(4)}" if m else former


def pin_survives(pin, meta_text, former_ids):
    kind, text = pin
    if kind == "hash":
        return text[:7] in meta_text
    if kind == "decl":
        return text in meta_text
    if kind == "former-id":
        return dated(text) in former_ids or text in meta_text
    if kind == "url":
        h = HASH.search(text)
        tail = text.rstrip("/").rsplit("/", 1)[-1].split("#")[0]
        return text in meta_text or bool(h and h.group(0)[:7] in meta_text and tail and tail in meta_text)
    return text in meta_text


BUILD_RX = re.compile(r"\b\d+\.\d+\.\d+(?:\+lean[\w.-]+)?|\bexp:[0-9a-f]{7,40}\b")
BARE_LINE_WORDS = 15        # a source line that says more than this in its own words is not a bare citation


def own_words(block_text):
    """Words of a line that are neither a pin nor a marker: what the line says for itself."""
    t = md.URL.sub(" ", block_text)
    t = md.CODE.sub(" ", t)
    for rx in (HASH, HASH_CUT, FILEISH, PIN_REF, BUILD_RX):
        t = rx.sub(" ", t)
    for _, _, rx in COMPILED:
        t = rx.sub(" ", t)
    t = PROV_LABEL.sub(" ", t, count=1)
    return len([w for w in md.words(t) if re.search(r"[A-Za-z]{2}", w)])


BUILD = re.compile(r"\b\d+\.\d+\.\d+(?:\+lean[\w.-]+)?|\bexp:[0-9a-f]{7,40}\b|\bSHA-?256\b|\bsha256\b")
CITATION_WORDS = 30


def citation_like(block_text):
    """A paragraph that is mostly pins: it names a commit, a digest, a build, a file or a numbered return and says
    at most CITATION_WORDS words of its own. Such a paragraph is a source line even without a label."""
    return bool(pins_in(block_text) or BUILD.search(block_text)) and own_words(block_text) <= CITATION_WORDS


def pin_status(block_text, meta_text, former_ids):
    """none: the line has no pin. only-here: at least one pin exists nowhere else in the record. kept: every pin
    on it is also in the record's stored metadata and the line says little else. kept-with-prose: the pins are
    kept but the line also speaks for itself (a warrant, a scope, a verdict). Returns (status, pins only here)."""
    pins = pins_in(block_text)
    if not pins:
        return "none", []
    lost = [p for p in pins if not pin_survives(p, meta_text, former_ids)]
    if lost:
        return "only-here", lost
    return ("kept" if own_words(block_text) <= BARE_LINE_WORDS else "kept-with-prose"), []


def scan_text(text, location, strong=None):
    """Occurrences in one piece of text. Each: family, pattern, text, start, end, location, role, cue, mixed."""
    out = []
    if not text:
        return out
    urls, codes = spans(md.URL, text), [m.span() for m in md.CODE.finditer(text)]
    for a, b, fam, pat in find(text):
        where = container(text, a, b, urls, codes)
        mixed = False
        if location in ("title", "heading", "concepts"):
            role, cue = "structural", location
        elif location in ("former-id", "citation"):
            role, cue = "identifier", location
        elif location == "revision-note":
            role, cue = "provenance", "audit-metadata"
        elif fam in ALWAYS_IDENTIFIER or where in ("url", "identifier"):
            role, cue = "identifier", where if where != "prose" else "pin"
        elif fam == "migration":
            role, cue = "provenance", "migration-boilerplate"
            mixed = False
        else:
            role, cue, mixed = prose_role(text, a, b, fam, strong)
        out.append({"family": fam, "pattern": pat, "text": text[a:b], "start": a, "end": b, "location": location,
                    "role": role, "cue": cue, "mixed": mixed,
                    "low_confidence": (fam, pat) in LOW_CONFIDENCE})
    # "the B3A06 and RR18 settings": an undecided marker joined to a decided one takes its role
    for i in range(len(out) - 2, -1, -1):
        o, nxt = out[i], out[i + 1]
        if o["role"] == "unclassified" and o["cue"] == "no-rule" and nxt["role"] in ("mathematical", "provenance") \
                and nxt["location"] == o["location"] and COORD.fullmatch(text[o["end"]:nxt["start"]]):
            o["role"], o["cue"] = nxt["role"], "coordinated"
    return out


COORD = re.compile(r"\s*(?:,|/|–|—|-|,?\s*and|,?\s*or|versus|vs\.?)\s*(?:the\s+)?")


def lookalikes(text, taken):
    """Code-shaped strings no family claimed: (shape, string) pairs, and current identifiers recognized on the way
    as (kind, string). URLs and code spans are skipped: names in them are formal identifiers."""
    masked = list(text)
    for a, b in taken + spans(md.URL, text) + [m.span() for m in md.CODE.finditer(text)]:
        for i in range(a, b):
            masked[i] = " "
    masked = "".join(masked)
    current = []
    for kind, rx in CURRENT_IDS:
        for m in rx.finditer(masked):
            current.append((kind, m.group(0)))
        masked = rx.sub(lambda m: " " * len(m.group(0)), masked)
    unknown = []
    for m in LOOKALIKE.finditer(masked):
        s = m.group(0)
        if not re.search(r"\d", s) and "-" not in s:
            continue
        unknown.append((re.sub(r"\d+", "#", s), s))
    return unknown, current


def strong_reason(block, prev_label):
    """Why a whole block is a source line: the migration tail, a source label at its start, a sources section, or
    a list entry directly under a source label. None when it is ordinary exposition."""
    if block.get("tail"):
        return "migration-tail"
    if PROV_LABEL.match(block["text"]):
        return "source-label"
    if not block.get("under_title") and PROV_SECTION.match(block.get("section") or ""):
        return "sources-section"
    if block["kind"] == "item" and prev_label:
        return "under-source-label"
    return None


def walk_strings(obj, path=()):
    if isinstance(obj, str):
        yield path, obj
    elif isinstance(obj, dict):
        for k in sorted(obj):
            yield from walk_strings(obj[k], path + (str(k),))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk_strings(v, path + (str(i),))


def meta_text_of(rec):
    """The record's stored metadata as one text: where a pin can survive outside the exposition."""
    fm = dict(rec.get("frontmatter") or {})
    fm.pop("concepts", None)
    rel = [{k: v for k, v in r.items() if k != "note"} if isinstance(r, dict) else r
           for r in fm.get("relations") or []]
    fm["relations"] = rel
    parts = [fm, rec.get("citations") or [], rec.get("former_ids") or [], rec.get("revisions") or [],
             rec.get("origin_commissions") or [], rec.get("source_commissions") or [], rec.get("file") or ""]
    return json.dumps(parts, sort_keys=True, ensure_ascii=False)


SPECIAL_FM = {"id", "kind", "grade", "state", "concepts", "version", "relations", "revisions", "lean", "bridge",
              "version_source", "checked_against", "migrated", "settled_by"}


def scan_record(rec, body_blocks=None):
    """All occurrences in one record, in a fixed order, with the context a decision needs.

    Returns {occurrences: [...], lookalikes: [(shape, text)], current_ids: [(kind, text)]}. Each occurrence adds
    block (index into the body's blocks, or None), line, pin_status and lost_pins (for provenance in the body)."""
    occ, look, cur = [], [], []
    fm = rec.get("frontmatter") or {}
    former = set(rec.get("former_ids") or [])
    meta = meta_text_of(rec)
    title = rec.get("title") or ""
    for o in scan_text(title, "title"):
        o.update(block=None, line=0)
        occ.append(o)
    bl = body_blocks if body_blocks is not None else md.blocks(rec.get("body") or "")
    prev_label = False
    for i, b in enumerate(bl):
        if b["kind"] == "rule":
            prev_label = False
            continue
        if b["kind"] == "title":
            if md.norm_text(b["text"]) == md.norm_text(title):
                continue
            loc, strong = "title", None
        elif b["kind"] == "heading":
            loc, strong = "heading", None
        else:
            loc = "body"
            strong = strong_reason(b, prev_label)
        found = scan_text(b["text"], loc, strong)
        status = None
        for o in found:
            o.update(block=i, line=b["line"])
            if o["role"] == "provenance" and loc == "body":
                if status is None:
                    status = pin_status(b["text"], meta, former)
                o["pin_status"], o["lost_pins"] = status[0], [p[1] for p in status[1]][:6]
            occ.append(o)
        if loc == "body" and b["kind"] != "code":
            u, c = lookalikes(b["text"], [(o["start"], o["end"]) for o in found])
            look += u
            cur += c
        if b["kind"] == "para":
            prev_label = bool(PROV_LABEL.match(b["text"])) and b["text"].rstrip().endswith(":")
        elif b["kind"] != "item":
            prev_label = False
    for c in rec.get("concepts") or fm.get("concepts") or []:
        for o in scan_text(str(c), "concepts"):
            o.update(block=None, line=0)
            occ.append(o)
    version = str(rec.get("version") if rec.get("version") is not None else fm.get("version") or "")
    if version == "N" or re.fullmatch(r"(?:N-r\d|[Vv]ersion\s+N|Gen\s?9|G9R?)", version):
        occ.append({"family": "gen9" if version.lower().startswith("g") else "version", "pattern": "version-field",
                    "text": version, "start": 0, "end": len(version), "location": "version-field",
                    "role": "mathematical", "cue": "version-field", "mixed": False, "low_confidence": False,
                    "block": None, "line": 0})
    for n, r in enumerate(fm.get("relations") or rec.get("relations_out") or []):
        note = r.get("note") if isinstance(r, dict) else None
        for o in scan_text(note or "", "relation-note"):
            o.update(block=None, line=0, relation=n)
            occ.append(o)
    for f in rec.get("former_ids") or []:
        occ.append({"family": "alias", "pattern": "dated-id", "text": f, "start": 0, "end": len(f),
                    "location": "former-id", "role": "identifier", "cue": "former-id", "mixed": False,
                    "low_confidence": False, "block": None, "line": 0})
    revs = fm.get("revisions") or rec.get("revisions") or []
    for path, s in walk_strings([{k: v for k, v in r.items() if k in ("reason", "why", "by", "commission")}
                                 if isinstance(r, dict) else r for r in revs]):
        for o in scan_text(s, "revision-note"):
            o.update(block=None, line=0)
            occ.append(o)
    cites = {"citations": rec.get("citations") if rec.get("citations") is not None else fm.get("lean"),
             "bridge": fm.get("bridge"), "version_source": fm.get("version_source")}
    for path, s in walk_strings(cites):
        if path and path[-1] in ("build", "source", "digest", "foundation", "sha256"):
            continue
        for o in scan_text(s, "citation"):
            o.update(block=None, line=0)
            occ.append(o)
    if fm.get("migrated") is True:
        occ.append({"family": "migration", "pattern": "migrated-flag", "text": "migrated: true", "start": 0,
                    "end": 14, "location": "frontmatter", "role": "provenance", "cue": "migration-boilerplate",
                    "mixed": False, "low_confidence": False, "block": None, "line": 0})
    for k in sorted(fm):
        if k in SPECIAL_FM:
            continue
        for path, s in walk_strings(fm[k]):
            for o in scan_text(s, "frontmatter"):
                o.update(block=None, line=0, field=k)
                occ.append(o)
    return {"occurrences": occ, "lookalikes": look, "current_ids": cur}


EXPOSITION = ("title", "heading", "body")
DISPLAYED = EXPOSITION + ("concepts", "relation-note", "version-field", "frontmatter")
STORED = ("former-id", "revision-note", "citation")


def work_of(role, statuses, mixed):
    """mechanical only for source lines every one of whose pins also sits in the record's metadata and which carry
    no mathematical cue; specialist for a reference doing mathematical work; otherwise unexamined."""
    if role == "mathematical":
        return "specialist"
    if role == "provenance" and statuses and all(s == "kept" for s in statuses) and not mixed:
        return "mechanical"
    return "unexamined"


AT_RISK = {
    "mathematical": "The reference stands where a condition, result, definition or example should be stated. "
                    "Deleting or renaming the string would leave the sentence without its mathematics.",
    "structural": "The card is titled, sectioned or indexed by a historical label. A retitle keeps the key, but "
                  "what the label distinguished from its neighbours must be said in words first.",
    "unclassified": "Not decided by rule: it may be a source pin or may stand for mathematics. Read before changing.",
    "pin-kept": "Nothing by rule: every pin on these lines is also in the record's stored metadata. The wording "
                "of the line itself goes.",
    "pin-only-here": "These lines carry pins found nowhere else in the record: {pins}. Removing the line without "
                     "moving them to recovery evidence loses the route to the source.",
    "pin-kept-with-prose": "Every pin on these lines is also in the record's metadata, but the lines say more "
                           "than the citation: a warrant, a scope or a review verdict that is stated nowhere "
                           "else by rule.",
    "pin-none": "No exact pin on these lines; what would go is their own wording (for a migration note, the reason "
                "a kind, grade or version was chosen).",
}
