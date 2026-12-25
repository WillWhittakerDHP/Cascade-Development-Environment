import CascadeMemory.Withdrawal.Records.RequestReply

/-!
# Replies when both sides hold evidence, or revise it

When the verdict is the disjunction with evidence `G` that the asker holds, the requirement is that of
`exists_correct_iff` (`exists_or_iff`).  If the answerer's evidence may be edited between calls, a
state from which it replies correctly determines the verdict on every question after every edit, however many requests
and reply bits there are (`eq_of_state_replies`).  With `card Q ≤ card R * c` every state that determines these verdicts
serves (`exists_state_replies_iff`).

When the evidence is a family `G` of grounds and the edits are the withdrawals of any set `T` of sources, the verdict on
`S` is `survives G (S ∪ T)` (`Grounds.survives_withdraw`, one source at a time).  If the empty question may be
asked, the state must then determine `minimals G`, and `minimals G` determines every verdict
(`Grounds.survives_iff_minimals_eq`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.RequestReply

variable {Q R : Type*} [Fintype Q] [Fintype R] {c : ℕ}

theorem exists_or_iff :
    (∃ (req : (Q → Bool) → Q → R) (rep : (Q → Bool) → R → Fin c → Bool)
        (dec : (Q → Bool) → Q → (Fin c → Bool) → Bool),
      ∀ F G q, (if G q then true else dec G q (rep F (req G q))) = (F q || G q)) ↔
      Fintype.card Q ≤ Fintype.card R * c := by
  rw [← exists_correct_iff]
  constructor
  · rintro ⟨req, rep, dec, h⟩
    exact ⟨⟨req fun _ => false, rep, dec fun _ => false⟩, fun F q => by simpa using h F (fun _ => false) q⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun _ => P.req, P.rep, fun _ => P.dec, fun F G q => ?_⟩
    cases G q <;> simp [hP F q]

omit [Fintype Q] [Fintype R] in
theorem eq_of_state_replies {X E σ : Type*} {f : X → E → Q → Bool} {st : X → σ} {req : Q → R}
    {rep : σ → E → R → Fin c → Bool} {dec : Q → (Fin c → Bool) → Bool}
    (h : ∀ x e q, dec q (rep (st x) e (req q)) = f x e q) {x x' : X} (e : st x = st x') : f x = f x' := by
  funext a q
  rw [← h, ← h, e]

theorem exists_state_replies_iff {X E σ : Type*} (hc : Fintype.card Q ≤ Fintype.card R * c) (f : X → E → Q → Bool)
    (st : X → σ) :
    (∃ (req : Q → R) (rep : σ → E → R → Fin c → Bool) (dec : Q → (Fin c → Bool) → Bool),
      ∀ x e q, dec q (rep (st x) e (req q)) = f x e q) ↔ ∀ x x', st x = st x' → f x = f x' := by
  constructor
  · rintro ⟨req, rep, dec, h⟩ x x' e
    exact eq_of_state_replies h e
  · intro h
    classical
    obtain ⟨P, hP⟩ := exists_correct_iff.2 hc
    refine ⟨P.req, fun s e => P.rep fun q => decide (∃ x, st x = s ∧ f x e q), P.dec, fun x e q => ?_⟩
    rw [hP, Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨y, hy, hf⟩ => h y x hy ▸ hf, fun hf => ⟨x, rfl, hf⟩⟩

end Cascade.Withdrawal.RequestReply
