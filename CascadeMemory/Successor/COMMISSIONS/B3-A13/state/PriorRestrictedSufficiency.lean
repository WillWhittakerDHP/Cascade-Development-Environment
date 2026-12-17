import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Bridge

open B027.HistoryRecords.B3A13Copy (before lawful present)


/-!
# RR-15 critic-2: sufficiency of the present relative to a fixed prior

Nothing here is adopted.  Statements on `B3A13.Change`'s own definitions.

`present_sufficient_iff` quantifies over *all* lawful history attributions.  Restricting the
history attributions instead of the grounds also weakens the law condition: if every history
attribution considered has its earlier coordinate in a fixed prior `A₀`, the present suffices for
every later ground about the past iff `τ` is backward-deterministic **on `A₀`**.

For the book-and-magazine law, `onlyBook` is not backward-deterministic
(`Table.onlyBook_not_backward`) but it is backward-deterministic on the prior
`A = exactly one is on the table` (`Table.onlyBook_backward_on_A`).  So among history attributions
whose past lies in `A`, the present determines the effect of every ground about the past; the
failure in `Table.present_forgets_past` uses `H₂`, whose earlier coordinate leaves `A`.
-/

set_option autoImplicit false

namespace B3A13.Change

variable {W : Type}

theorem present_sufficient_on_iff (τ : W → W → Prop) (A₀ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w hw v hv w' htw htv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have hsw : ({(w, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htw, hw⟩
    have hsv : ({(v, w')} : Set (W × W)) ⊆ lawful τ ∩ before A₀ := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨htv, hv⟩
    have := h _ _ hsw hsv hp {w}
    have hm : w' ∈ present ({(w, w')} ∩ before {w}) := ⟨(w, w'), ⟨rfl, rfl⟩, rfl⟩
    rw [this] at hm
    obtain ⟨⟨a, b⟩, ⟨hab, ha⟩, -⟩ := hm
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hab
    simp only [before, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
    rw [hab.1] at ha; exact ha.symm
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) ⊆ present (H' ∩ before ψ) := by
      intro H H' hH hH' hp ψ x hx
      obtain ⟨⟨w, w'⟩, ⟨hwH, hwψ⟩, rfl⟩ := hx
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e : w = v := hb w (hH hwH).2 v (hH' hvH).2 _ (hH hwH).1 (hH' hvH).1
      subst e
      exact ⟨(w, w''), ⟨hvH, hwψ⟩, rfl⟩
    intro H H' hH hH' hp ψ
    exact Set.Subset.antisymm (key H H' hH hH' hp ψ) (key H' H hH' hH hp.symm ψ)

/-- `onlyBook` is backward-deterministic on the prior "exactly one is on the table". -/
theorem Table.onlyBook_backward_on_A :
    ∀ w ∈ Table.A, ∀ v ∈ Table.A, ∀ w' : Table.C, Table.onlyBook w w' → Table.onlyBook v w' →
      w = v := by
  rintro ⟨b, m⟩ hw ⟨b', m'⟩ hv ⟨x, y⟩ h1 h2
  simp only [Table.A, Table.onlyBook, Set.mem_ofPred_eq] at hw hv h1 h2
  subst h1; subst h2
  cases b <;> cases b' <;> cases y <;>
    first | rfl | exact absurd rfl hw | exact absurd rfl hv

/-- Hence, among history attributions whose past lies in `A`, the present determines the effect
of every later ground about the past, although `onlyBook` is not backward-deterministic. -/
theorem Table.present_sufficient_on_A :
    ∀ H H' : Set (Table.C × Table.C), H ⊆ lawful Table.onlyBook ∩ before Table.A →
      H' ⊆ lawful Table.onlyBook ∩ before Table.A → present H = present H' →
      ∀ ψ : Set Table.C, present (H ∩ before ψ) = present (H' ∩ before ψ) :=
  (present_sufficient_on_iff _ _).mpr Table.onlyBook_backward_on_A

end B3A13.Change

#print axioms B3A13.Change.present_sufficient_on_iff
#print axioms B3A13.Change.Table.present_sufficient_on_A
