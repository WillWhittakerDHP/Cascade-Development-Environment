import Organization.Redescription
import Form.Identity

/-!
# Organization.Redescription.WithoutSection — a route-conservative split without a section

`Organization.Redescription.Gen.Section.route_conservative` proves that a section makes a coarsening
route-conservative.  The converse fails: a certified coarsening whose fine presentation adds a settled
*point* `9` as a declared part of the open holder `2` is route-conservative for every old-grain route
question (`route_fields_equal`), and has no section (`no_section`) — a section must choose a non-point
fine holder for `2` and then cannot cover the settled point.  The failure is not about licensing (there
are no closed boundaries).  So route-conservativity of a split is **implied by**, not equivalent to, the
existence of a section.  No characterization of route-conservative splits is given here.
-/

namespace Organization.Redescription.WithoutSection
open Form Form.Pres Organization.Redescription.Gen

/-- Coarse: one open holder `2`. -/
def Pc : Pres := ⟨[2], [], [2], [], [], [], [], []⟩
/-- Fine: `2` open, with a declared settled point part `9`. -/
def Pf : Pres := ⟨[2, 9], [(9, 2)], [2], [], [], [], [], []⟩

def cm (o : Nat) : Nat := if o = 9 then 2 else o

theorem wd : Pc.wellDeclared = true ∧ Pf.wellDeclared = true := by decide

/-- A certified coarsening. -/
def K : Coarsening Pf Pc := Coarsening.ofCheck cm (by decide)

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 2 ∨ o = 9 := by
  have hm := Pf.mem_refs_of_isHolder h
  simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm

theorem Pc_holder {o : Nat} (h : Pc.isHolder o = true) : o = 2 := by
  have hm := Pc.mem_refs_of_isHolder h
  simpa [Pc] using hm

/-- **No section exists.** -/
theorem no_section : Section K → False := by
  intro Sc
  obtain ⟨hh, hc, hp⟩ := Sc.sec_holder 2 (by decide)
  have hs : Sc.sec 2 = 2 := by
    rcases Pf_holder hh with h | h
    · exact h
    · rw [h] at hp; exact absurd (hp (by decide)) (by decide)
  rcases Sc.pres 9 (by decide) (by decide) with ⟨h, hmem, h9⟩ | ⟨y, hy, -, hall⟩
  · obtain ⟨hhol, hnp⟩ := Sc.extras_holder h hmem
    rcases Pf_holder hhol with rfl | rfl
    · exact absurd h9 (by decide)
    · exact absurd hnp (by decide)
  · have hy2 : y = 2 := by simpa [Pc] using hy
    subst hy2
    have := hall 2 (by decide) (by decide)
    rw [hs] at this
    exact absurd this (by decide)

theorem Pf_lic (oa oc : Option Nat) : Pf.lic oa oc = true := by
  simp [Pres.lic, Pres.excl, Pf]

/-- Shift every leaf by `10`. -/
def ρ (a : Nat) : Nat := a + 10
def ι (b : Nat) : Nat := b - 10

/-- The fine preimage: the shifted coarse completion plus the point's own leaf `9`. -/
def up (G : Comp) : Comp :=
  let G' := Form.Pres.rename ρ ι G
  ⟨9 :: G'.leaves, fun a => if a = 9 then some 9 else G'.owner a, G'.E⟩

theorem renameOK {G : Comp} (hG : Pc.Completes G) : Form.Pres.RenameOK Pc G ρ ι :=
  ⟨fun a _ => by simp [ρ, ι], fun a ha o ho hp => by
    have := Pc_holder (hG.own a ha o ho).1; subst this; exact absurd hp (by decide)⟩

theorem ge10 {G : Comp} {a : Nat} (ha : a ∈ (Form.Pres.rename ρ ι G).leaves) : 10 ≤ a := by
  simp only [Form.Pres.rename, List.mem_map] at ha
  obtain ⟨x, -, rfl⟩ := ha; simp [ρ]

theorem up_completes {G : Comp} (hG : Pc.Completes G) : Pf.Completes (up G) := by
  have hG' := Form.Pres.rename_completes hG (renameOK hG)
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx _ => ?_, fun e _ => Pf_lic _ _, fun e he => ?_⟩
  · have := hG'.edges e he
    exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
  · simp only [up] at ho ha
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp at ho; subst ho; exact ⟨by decide, fun _ => rfl⟩
    · have hne : a ≠ 9 := fun h => by have := ge10 ha'; omega
      rw [if_neg hne] at ho
      have := Pc_holder (hG'.own a ha' o ho).1; subst this
      exact ⟨by decide, fun h => absurd h (by decide)⟩
  · refine ⟨9, List.mem_cons_self, 9, by simp [up], ?_⟩
    simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  · simp [Pf] at he

/-- **Route-conservativity holds** for every old-grain route question (both directions). -/
theorem route_fields_equal {S T : List Nat} (hS : ∀ x ∈ S, x ∈ Pc.refs) (hT : ∀ y ∈ T, y ∈ Pc.refs)
    (ℓ : Nat) (b : Prop) :
    (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, Pf.Completes H ∧ (Pf.Ans H S T ℓ ↔ b)) := by
  constructor
  · rintro ⟨G, hG, hb⟩
    have hok := renameOK hG
    have hG' := Form.Pres.rename_completes hG hok
    refine ⟨up G, up_completes hG, ?_⟩
    rw [← K.ans_coarsen (up_completes hG) hS hT]
    have : Pc.Ans (K.coarsen (up G)) S T ℓ ↔ Pc.Ans (Form.Pres.rename ρ ι G) S T ℓ := by
      refine Form.Pres.ans_congr Pc (G := K.coarsen (up G))
        (H := Form.Pres.rename ρ ι G) rfl (fun e he => ?_) S T ℓ
      have hl := hG'.edges e he
      have own_eq : ∀ a ∈ (Form.Pres.rename ρ ι G).leaves,
          (K.coarsen (up G)).owner a = (Form.Pres.rename ρ ι G).owner a := by
        intro a ha
        have hne : a ≠ 9 := fun h => by have := ge10 ha; omega
        show ((up G).owner a).map K.cmap = _
        simp only [up]; rw [if_neg hne]
        cases ho : (Form.Pres.rename ρ ι G).owner a with
        | none => rfl
        | some o =>
          have := Pc_holder (hG'.own a ha o ho).1; subst this; rfl
      exact ⟨own_eq _ hl.1, own_eq _ hl.2⟩
    rw [this, Form.Pres.ans_rename hG hok]; exact hb
  · rintro ⟨H, hH, hb⟩
    exact ⟨K.coarsen H, K.coarsen_completes hH, by rw [K.ans_coarsen hH hS hT]; exact hb⟩

/-- **The converse of "section ⇒ route-conservative" fails.** -/
theorem conservative_without_section :
    (∀ (S T : List Nat), (∀ x ∈ S, x ∈ Pc.refs) → (∀ y ∈ T, y ∈ Pc.refs) → ∀ ℓ (b : Prop),
      (∃ G, Pc.Completes G ∧ (Pc.Ans G S T ℓ ↔ b)) ↔ (∃ H, Pf.Completes H ∧ (Pf.Ans H S T ℓ ↔ b))) ∧
      (Section K → False) :=
  ⟨fun _ _ hS hT ℓ b => route_fields_equal hS hT ℓ b, no_section⟩

end Organization.Redescription.WithoutSection
