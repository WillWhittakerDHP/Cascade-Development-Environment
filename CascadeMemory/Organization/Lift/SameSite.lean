import Organization.Occurrence

/-!
# The every-pair lift as a polarity, and relations at one site

The every-pair lift is the polarity of `R` read as an incidence of `A` in `B` (`all_iff_subset_down`).  The some-pair
and coverage lifts sit on the covariant adjunction `Organization.Incidence.img_gc` instead
(`Organization.Lift.ex_iff_exImg`, `Organization.Lift.cov_iff_subset`).

For `L M : O → X → Prop`, between occurrences and portions, three facts are distinct.  Some occurrence does both iff the
composite `L° ; M` through occurrences is nonempty.  Some portion receives both iff the composite `L ; M°` through
portions is nonempty.  One fitting does both iff the meet of `L` and `M` is nonempty, and this gives both composites
(`sameOcc_iff_comp`, `sameWit_iff_comp`, `sameFit_imp`), and not conversely (`sameOcc_sameWit_not_sameFit`).
-/

namespace Cascade.Organization.Lift.SameSite
open _root_.Organization.Lift

variable {A B : Type} {R : A → B → Prop} {U : Set A} {V : Set B}

theorem all_iff_subset_down : All R U V ↔ U ⊆ Organization.Incidence.down R V :=
  ⟨fun h a ha b hb => h a ha b hb, fun h a ha b hb => h ha b hb⟩

section SameSite
variable {O X : Type} (L M : O → X → Prop)

def SameOcc : Prop := ∃ o, (∃ x, L o x) ∧ ∃ x, M o x
def SameWit : Prop := ∃ x, (∃ o, L o x) ∧ ∃ o, M o x
def SameFit : Prop := ∃ o x, L o x ∧ M o x

theorem sameOcc_iff_comp : SameOcc L M ↔ ∃ x y, comp (conv L) M x y := by
  constructor
  · rintro ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, o, hx, hy⟩
  · rintro ⟨x, y, o, hx, hy⟩; exact ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩

theorem sameWit_iff_comp : SameWit L M ↔ ∃ o o', comp L (conv M) o o' := by
  constructor
  · rintro ⟨x, ⟨o, hx⟩, ⟨o', hy⟩⟩; exact ⟨o, o', x, hx, hy⟩
  · rintro ⟨o, o', x, hx, hy⟩; exact ⟨x, ⟨o, hx⟩, ⟨o', hy⟩⟩

theorem sameFit_imp : SameFit L M → SameOcc L M ∧ SameWit L M := by
  rintro ⟨o, x, hl, hm⟩; exact ⟨⟨o, ⟨x, hl⟩, ⟨x, hm⟩⟩, ⟨x, ⟨o, hl⟩, ⟨o, hm⟩⟩⟩

theorem sameFit_iff_diag : SameFit L M ↔ ∃ x, comp (conv L) M x x := by
  constructor
  · rintro ⟨o, x, hl, hm⟩; exact ⟨x, o, hl, hm⟩
  · rintro ⟨x, o, hl, hm⟩; exact ⟨o, x, hl, hm⟩

end SameSite

theorem sameOcc_sameWit_not_sameFit :
    SameOcc (O := Bool) Eq Ne ∧ SameWit (X := Bool) Eq Ne ∧ ¬ SameFit (O := Bool) Eq Ne := by
  unfold SameOcc SameWit SameFit
  decide

end Cascade.Organization.Lift.SameSite
