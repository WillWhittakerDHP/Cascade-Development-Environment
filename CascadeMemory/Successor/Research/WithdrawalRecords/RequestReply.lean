import Mathlib

/-!
# One-round request/reply (B051, Setting B)

Questions `Q`, requests `R`, replies `Fin c → Bool`. The asker sends `req q`, the
answerer (who holds `F : Q → Bool`) replies `rep F (req q)`, and the asker decodes.
-/

namespace WithdrawalRecords.RequestReply

variable {Q R : Type*} [Fintype Q] [Fintype R] {c : ℕ}

structure Protocol (Q R : Type*) (c : ℕ) where
  req : Q → R
  rep : (Q → Bool) → R → (Fin c → Bool)
  dec : Q → (Fin c → Bool) → Bool

def Protocol.Correct (P : Protocol Q R c) : Prop :=
  ∀ (F : Q → Bool) (q : Q), P.dec q (P.rep F (P.req q)) = F q

omit [Fintype Q] [Fintype R] in
lemma Protocol.rep_injective {P : Protocol Q R c} (hP : P.Correct) :
    Function.Injective P.rep := by
  intro F G h
  funext q
  rw [← hP F q, ← hP G q, h]

/-- B1, lower bound: a correct protocol forces `card Q ≤ card R * c`. -/
theorem card_le_of_correct {P : Protocol Q R c} (hP : P.Correct) :
    Fintype.card Q ≤ Fintype.card R * c := by
  classical
  have h := Fintype.card_le_of_injective _ (Protocol.rep_injective hP)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h
  rw [mul_comm]; exact this

/-- B1, upper bound: if `card Q ≤ card R * c`, split `Q` into `card R` groups of at most
`c` questions (an injection `Q ↪ R × Fin c`). -/
theorem exists_correct_of_card_le (h : Fintype.card Q ≤ Fintype.card R * c) :
    ∃ P : Protocol Q R c, P.Correct := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := R × Fin c)
    (by simpa [Fintype.card_prod] using h)
  refine ⟨⟨fun q => (e q).1,
    fun F r i => decide (∃ q, e q = (r, i) ∧ F q = true),
    fun q reply => reply (e q).2⟩, ?_⟩
  intro F q
  simp only
  rcases hq : F q with _ | _
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro q' hq'
    have : q' = q := e.injective (by rw [hq'])
    subst this; simp [hq]
  · simp only [decide_eq_true_eq]
    exact ⟨q, rfl, hq⟩

/-- B1: a correct one-round protocol exists iff `card Q ≤ card R * c`. This holds with no
side conditions (empty `Q`, empty `R` and `c = 0` included). -/
theorem exists_correct_iff :
    (∃ P : Protocol Q R c, P.Correct) ↔ Fintype.card Q ≤ Fintype.card R * c :=
  ⟨fun ⟨_, hP⟩ => card_le_of_correct hP, exists_correct_of_card_le⟩

omit [Fintype R] in
/-- B2: any answerer state `σ` from which replies are computed has `2 ^ card Q` states. -/
theorem state_card_ge {σ : Type*} [Fintype σ] {P : Protocol Q R c} (hP : P.Correct)
    (st : (Q → Bool) → σ) (rep' : σ → R → (Fin c → Bool))
    (hrep : ∀ F, P.rep F = rep' (st F)) :
    2 ^ Fintype.card Q ≤ Fintype.card σ := by
  classical
  have hinj : Function.Injective st := by
    intro F G h
    apply Protocol.rep_injective hP
    rw [hrep, hrep, h]
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_bool] using this

end WithdrawalRecords.RequestReply
