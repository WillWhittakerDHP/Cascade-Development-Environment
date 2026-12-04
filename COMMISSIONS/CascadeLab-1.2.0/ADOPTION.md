# CascadeLab 1.2.0: adoption

**Adopted by Will (Owner), 4 December 2026,** in conversation with the lead engineer: "Let's adopt 1.2.0."

## What was adopted
- The candidate in [REPORT.md](REPORT.md): sealed claims (`bank_seal`, `bank_draw(seal_id)`, `bank_answers`, `bank_unseal`, `bank_amend`), the reference shelf (`bank_find`), and per-participant, per-commission reference exposure.
- **The builder's judgment calls**, which the Owner approved on 4 December. Most notably:
  - a search result counts as looking (scoped to that participant and commission);
  - unsealing waits for every draw tied to the seal.

## Changed at adoption (engineering to-dos, 3 December, items 2 and 3)
- **Rebased on CascadeLab 1.1.1** (the foundation follows `cascade.active_release`), and on `main` with the `bank_close` fix (outcome is `completed`, `failed` or `withdrawn`, plus a `note`) and the case-text check.
- **The sealer can't answer:** `bank_answers` is refused when `participant_id` is the seal's `sealed_by`.
- **No answers after a draw is closed.**
- **`participant_id` is required** on `bank_add`, `bank_open`, `bank_note`, `bank_flag`, `bank_retire`, `bank_answers`, `bank_unseal` and `bank_amend`. The default `"claude"` is removed, since it silently misattributed exposure.
- **Documented on the tools:** the three exposure kinds (`bank_exposure`); that pre-1.2.0 openings stay global (`bank_find`). The `exploratory` label was already explained on `bank_draw`.
- **Tests:** `selftest` 126 OK, adding `SealedClaims.test_sealer_cannot_answer_and_closed_draws_take_no_answers`. `test_bank_service_1_2`, `bank_close_test` 7/7 and `protected_text_test` 7/7 also pass.

## Deployment
Through `apply.sh` (step 60), from `main`. Afterwards, read-only checks: `bank_status` and `bank_exposure` report the same head and event count, and the same excluded families.
