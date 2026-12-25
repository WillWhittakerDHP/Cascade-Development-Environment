import CascadeMemory.Organization.Guarantees.Messages

/-!
# Exact covers from two-way exchanges

In an exchange of `k` rounds (`exchange`) one side sees the row and the other the column, and each message depends on
the sender's own input and the messages so far.  The pairs with a given transcript then form a rectangle
(`exchange_rect`).  If the transcripts `t` have this property (the hypothesis `rect` of `coverNum_le_accepting`) and
settle success, at least `coverNum` of them are accepting; so this holds of exchanges with any number of rounds
(`coverNum_le_accepting_exchange`).  Sending the row class first and the result second gives at most `rowsNum` accepting
transcripts (`accepting_rowFirst_le`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

variable {m n : ℕ}

theorem coverNum_le_accepting {τ : Type*} [DecidableEq τ] {M : Fin m → Fin n → Bool} (t : Fin m → Fin n → τ)
    (rect : ∀ r c r' c', t r c = t r' c' → t r c' = t r c) (accept : τ → Bool) (h : ∀ r c, accept (t r c) = M r c) :
    coverNum M ≤ {x ∈ Finset.univ.image fun p : Fin m × Fin n => t p.1 p.2 | accept x = true}.card := by
  refine (coverNum_le M (K := ({x ∈ Finset.univ.image fun p : Fin m × Fin n => t p.1 p.2 | accept x = true}).image
    fun x => (Finset.univ.filter fun r => ∃ c, t r c = x, Finset.univ.filter fun c => ∃ r, t r c = x))
    fun r c => ?_).trans Finset.card_image_le
  rw [Finset.exists_mem_image, ← h r c]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · exact fun hx => ⟨_, ⟨⟨(r, c), rfl⟩, hx⟩, ⟨c, rfl⟩, r, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, ⟨c', hc⟩, r', hr⟩
    rwa [rect r c' r' c (hc.trans hr.symm), hc]

/-- The transcript after `k` rounds, latest message first.  In each round the side that sees the row sends by `f`, then
the side that sees the column by `g`. -/
def exchange {β : Type*} (f : List β → Fin m → β) (g : List β → Fin n → β) : ℕ → Fin m → Fin n → List β
  | 0, _, _ => []
  | k + 1, r, c =>
    let h := exchange f g k r c
    g (f h r :: h) c :: f h r :: h

theorem exchange_rect {β : Type*} (f : List β → Fin m → β) (g : List β → Fin n → β) (k : ℕ) (r : Fin m) (c : Fin n)
    (r' : Fin m) (c' : Fin n) (h : exchange f g k r c = exchange f g k r' c') :
    exchange f g k r c' = exchange f g k r c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [exchange, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    simp only [ih h3, and_true]
    rw [h1, ← h2, ← h3]

theorem coverNum_le_accepting_exchange {β : Type*} [DecidableEq β] {M : Fin m → Fin n → Bool} (f : List β → Fin m → β)
    (g : List β → Fin n → β) (k : ℕ) (accept : List β → Bool) (h : ∀ r c, accept (exchange f g k r c) = M r c) :
    coverNum M ≤
      {x ∈ Finset.univ.image fun p : Fin m × Fin n => exchange f g k p.1 p.2 | accept x = true}.card :=
  coverNum_le_accepting _ (exchange_rect f g k) accept h

theorem accepting_rowFirst_le (M : Fin m → Fin n → Bool) :
    {x ∈ Finset.univ.image fun p : Fin m × Fin n => (M p.1, M p.1 p.2) | x.2 = true}.card ≤ rowsNum M := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    obtain ⟨⟨p, rfl⟩, -⟩ := hx
    exact Finset.mem_image_of_mem M (Finset.mem_univ p.1)
  · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy h
    simp at hx hy h
    simp [h, hx.2, hy.2]

end Cascade.Organization.Guarantees
