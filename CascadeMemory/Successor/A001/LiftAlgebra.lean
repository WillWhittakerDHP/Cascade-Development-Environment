import Organization.Occurrence

/-!
# A001 — Lifts and same-site relations in the relational calculus

* The every-pair lift is the incidence polarity (`all_iff_subset_down`): `All R U V ↔ U ⊆ down R V`,
  with `R` read as an incidence of `A` in `B`.  (`Ex` and `Cov` sit on the covariant adjunction
  `img_gc`, already in the release as `ex_iff_exImg`, `cov_iff_subset`.)
* One occurrence, one witness, one fitting (Book II §5): for `L M : O → X → Prop`,
  some occurrence does both ⇔ the composite through occurrences `L° ; M` is nonempty;
  some portion receives both ⇔ the composite through portions `L ; M°` is nonempty;
  one fitting ⇔ the meet `L ∩ M` is nonempty.  The fitting gives both composites.
-/

namespace A001.LiftAlgebra
open Organization.Lift
open Cascade.Relational (comp)
open Organization.Incidence (dual)

variable {A B : Type} {R : A → B → Prop} {U : Set A} {V : Set B}

/-- **The every-pair lift is the polarity of the incidence `R`.** -/
theorem all_iff_subset_down : All R U V ↔ U ⊆ Organization.Incidence.down R V :=
  ⟨fun h a ha b hb => h a ha b hb, fun h a ha b hb => h ha b hb⟩

section SameSite
variable {O X : Type} (L M : O → X → Prop)

def SameOcc : Prop := ∃ o, (∃ x, L o x) ∧ ∃ x, M o x
def SameWit : Prop := ∃ x, (∃ o, L o x) ∧ ∃ o, M o x
def SameFit : Prop := ∃ o x, L o x ∧ M o x

/-- One occurrence: the composite through occurrences `L° ; M` is inhabited. -/
theorem sameOcc_iff_comp : SameOcc L M ↔ ∃ x y, comp (dual L) M x y := by
  constructor
  · rintro ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, o, hx, hy⟩
  · rintro ⟨x, y, o, hx, hy⟩; exact ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩

/-- One witness: the composite through portions `L ; M°` is inhabited. -/
theorem sameWit_iff_comp : SameWit L M ↔ ∃ o o', comp L (dual M) o o' := by
  constructor
  · rintro ⟨x, ⟨o, hx⟩, ⟨o', hy⟩⟩; exact ⟨o, o', x, hx, hy⟩
  · rintro ⟨o, o', x, hx, hy⟩; exact ⟨x, ⟨o, hx⟩, ⟨o', hy⟩⟩

/-- A fitting is a point of the meet; it gives both composites, with a common middle witness. -/
theorem sameFit_imp : SameFit L M → SameOcc L M ∧ SameWit L M := by
  rintro ⟨o, x, hl, hm⟩; exact ⟨⟨o, ⟨x, hl⟩, ⟨x, hm⟩⟩, ⟨x, ⟨o, hl⟩, ⟨o, hm⟩⟩⟩

/-- A fitting is exactly a composite through occurrences whose two portion witnesses coincide. -/
theorem sameFit_iff_diag : SameFit L M ↔ ∃ x, comp (dual L) M x x := by
  constructor
  · rintro ⟨o, x, hl, hm⟩; exact ⟨x, o, hl, hm⟩
  · rintro ⟨x, o, hl, hm⟩; exact ⟨o, x, hl, hm⟩

end SameSite

end A001.LiftAlgebra
