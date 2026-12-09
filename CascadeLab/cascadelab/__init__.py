"""CascadeLab — research instruments for Cascade (separately versioned; not mathematics).

Authority: the selected Cascade foundation's Lean definitions (exact source, see `foundation.py`) are
authoritative for meaning.  Lab instruments call that native source, or challenge it with independently
organized bounded methods; they never redefine its semantics. See START_HERE.md and PROCEDURE.md.
"""
VERSION = "1.16.0"
LAB_ID = "CascadeLab-1.16.0"

# Original N: the identity a STANDALONE Lab (no repository VERSIONS.json beside it) works with, from its INPUTS/.
# Inside the repository the foundation comes from VERSIONS.json through foundation.py.
N_ARCHIVE = "Cascade_Books_I_II_Canonical_Version_N_2026-12-01.zip"
N_ARCHIVE_SHA256 = "023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91"
N_MANIFEST_SHA256 = "554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2"
N_NATIVE_FILES = 374
# The Lean a standalone Lab (original N) expects. In the repository and on the server the expected Lean follows the
# foundation in use (env.expected_lean(): the server build's registered toolchain, else the foundation's runtime lock).
LEAN_VERSION = "4.35.0"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"

BANK_ARCHIVE = "Cascade_Gen9_Case_Bank_Companion.zip"
BANK_ARCHIVE_SHA256 = "551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d"
BANK_COLLECTION_SHA256 = "99b12c53234d72569611ec3c8f03e125e8ac058a34c093ddc6dea07dad37a8c3"
BANK_SAMPLER_SHA256 = "9f354e50d96046e40fa21a3784a70eb8e27444950676e3d88694a550ec621701"
BANK_TESTS_SHA256 = "90102771c32ba82e2e7cc606e0f0d1f05b77042244074e74946728717818053e"
# CascadeLab 1.13.0: the casebook sampler (cascadelab/bank/casebook_sampler.py), the original plus a recorded population.
# 1.16.0: a population may also be a setting (residential or other), alone or within a casebook.
BANK_CASEBOOK_SAMPLER_SHA256 = "b8aaf662a6dca08277da53daae1ebc06c394d0488d5b81c4abc9c97be6752f03"
