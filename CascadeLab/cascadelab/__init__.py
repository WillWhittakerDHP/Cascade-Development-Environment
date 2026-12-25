"""CascadeLab — research instruments for Cascade (separately versioned; not mathematics).

Authority: the selected Cascade foundation's Lean definitions (exact source, see `foundation.py`) are
authoritative for meaning.  Lab instruments call that native source, or challenge it with independently
organized bounded methods; they never redefine its semantics. See START_HERE.md and PROCEDURE.md.
"""
VERSION = "1.24.4"
LAB_ID = "CascadeLab-1.24.4"

# The active release's source, for a STANDALONE Lab (no repository VERSIONS.json beside it). Inside the repository the
# foundation comes from VERSIONS.json through foundation.py, and the tests hold these to it.
FOUNDATION_ID = "1.0.1"
FOUNDATION_ARCHIVE = "sources/1.0.1/Cascade_1.0.1_NATIVE_2026-12-04.zip"
FOUNDATION_ARCHIVE_SHA256 = "aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2"
FOUNDATION_MANIFEST_SHA256 = "385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6"
FOUNDATION_NATIVE_FILES = 379
# The Lean a standalone Lab expects. In the repository and on the server the expected Lean follows the
# foundation in use (env.expected_lean(): the server build's registered toolchain, else the foundation's runtime lock).
LEAN_VERSION = "4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

BANK_ARCHIVE = "Cascade_Gen9_Case_Bank_Companion.zip"
BANK_ARCHIVE_SHA256 = "551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d"
BANK_COLLECTION_SHA256 = "99b12c53234d72569611ec3c8f03e125e8ac058a34c093ddc6dea07dad37a8c3"
BANK_SAMPLER_SHA256 = "9f354e50d96046e40fa21a3784a70eb8e27444950676e3d88694a550ec621701"
BANK_TESTS_SHA256 = "90102771c32ba82e2e7cc606e0f0d1f05b77042244074e74946728717818053e"
# CascadeLab 1.13.0: the casebook sampler (cascadelab/bank/casebook_sampler.py), the original plus a recorded population.
# 1.16.0: a population may also be a setting (residential or other), alone or within a casebook.
BANK_CASEBOOK_SAMPLER_SHA256 = "043860390d1584ecf804a300cb52e2fed5a5d50a4ab669da0c613d8fcb34be68"
