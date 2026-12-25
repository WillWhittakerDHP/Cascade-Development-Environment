import Form.LeafClaim
import CascadeMemory.Organization.Redescription.MultiSection

/-!
# A portion split into open parts keeps every answer field of the portion language

Relabelling the owners of a completion preserves every claim whose names the relabelling respects (`relabel_holds`).

The coarse presentation `P0` has an open portion `3`; the fine one `P1` gives it the open parts `4` and `5`. Choosing
`4` and `5` for `3` is a `MultiSection` (`multiSection`) along which connections also lift backwards, so the answer
fields of old questions under old premises agree (`full_split_fields`). The fields are sets of answers over the whole
families; two completions related by the split can answer differently (`related_pair_not_invariant`). For a settled
point split into a closed whole of two points a route field changes (`PointSplit.Model.route_fields_split`). The
language of bound leaves `Form.LeafClaim.Claim`, which has equality, separates the two presentations: that `3` has at
least two leaves is true in every completion of `P1` and undetermined on `P0` (`native_separates_full_split`).
-/

namespace Cascade.Organization.Redescription.LeafSplit
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen
open Cascade.Form.LeafClaim.PortionFormulas (QF LVal qField)

def relabel (κ : Nat → Nat) (G : Comp) : Comp := ⟨G.leaves, fun b => (G.owner b).map κ, G.E⟩

section Relabel
variable {Pf Pc : Pres} {κ : Nat → Nat} {G : Comp}

/-- Decidable conditions under which relabelling sends `Pf`-completions to `Pc`-completions. -/
structure RelabelOK (Pf Pc : Pres) (κ : Nat → Nat) (V : List Nat) : Prop where
  hold : ∀ o ∈ Pf.holders, Pc.isHolder (κ o) = true
  point : ∀ o ∈ Pf.holders, Pc.isPoint (κ o) = true → κ o = o ∧ Pf.isPoint o = true
  ups : ∀ o ∈ Pf.holders, ∀ x ∈ V, (x ∈ Pc.ups (κ o) ↔ x ∈ Pf.ups o)
  refs : ∀ x ∈ Pc.refs, x ∉ Pc.unsettled → x ∈ V ∧ x ∈ Pf.refs ∧ x ∉ Pf.unsettled
  known : ∀ e ∈ Pc.known, e ∈ Pf.known ∧ e.1 ∈ V ∧ e.2 ∈ V
  closedB : Pc.closedB = []
  excluded : Pc.excluded = []

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance (Pf Pc : Pres) (κ : Nat → Nat) (V : List Nat) : Decidable (RelabelOK Pf Pc κ V) :=
  @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
    inferInstance

theorem lic_trivial (hc : Pc.closedB = []) (hx : Pc.excluded = []) (oa oc : Option Nat) :
    Pc.lic oa oc = «true» := by
  simp [Pres.lic, Pres.excl, hc, hx]

theorem relabel_den {V : List Nat} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) {x a : Nat} (hx : x ∈ V)
    (ha : a ∈ G.leaves) : Pc.den (relabel κ G) x a ↔ Pf.den G x a := by
  simp only [den, relabel]
  constructor
  · rintro ⟨o', ho', hxo'⟩
    cases ho : G.owner a with
    | none => rw [ho] at ho'; cases ho'
    | some o =>
      rw [ho, Option.map_some, Option.some.injEq] at ho'; subst ho'
      exact ⟨o, rfl, (ok.ups o ((Pf.mem_holders).2 (hG.own a ha o ho).1) x hx).1 hxo'⟩
  · rintro ⟨o, ho, hxo⟩
    exact ⟨κ o, by rw [ho]; rfl, (ok.ups o ((Pf.mem_holders).2 (hG.own a ha o ho).1) x hx).2 hxo⟩

theorem relabel_completes {V : List Nat} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) :
    Pc.Completes (relabel κ G) where
  edges := hG.edges
  own a ha o' ho' := by
    simp only [relabel] at ho' ha
    cases ho : G.owner a with
    | none => rw [ho] at ho'; cases ho'
    | some o =>
      rw [ho, Option.map_some, Option.some.injEq] at ho'; subst ho'
      have hh := (Pf.mem_holders).2 (hG.own a ha o ho).1
      refine ⟨ok.hold o hh, fun hp => ?_⟩
      obtain ⟨e, hpf⟩ := ok.point o hh hp
      rw [e]; exact (hG.own a ha o ho).2 hpf
  pres x hx hm := by
    obtain ⟨hV, hx', hm'⟩ := ok.refs x hx hm
    obtain ⟨a, ha, hd⟩ := hG.pres x hx' hm'
    exact ⟨a, ha, (relabel_den ok hG hV ha).2 hd⟩
  lic e _ := lic_trivial ok.closedB ok.excluded _ _
  kn e he := by
    obtain ⟨he', h1, h2⟩ := ok.known e he
    obtain ⟨f, hf, d1, d2⟩ := hG.kn e he'
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (relabel_den ok hG h1 l1).2 d1, (relabel_den ok hG h2 l2).2 d2⟩

theorem relabel_cover {V : List Nat} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) :
    PortionCover Pf Pc V G (relabel κ G) id :=
  ⟨hG.edges, fun _ h => h, fun a h => ⟨a, h, rfl⟩, fun _ hx _ hb => (relabel_den ok hG hx hb).symm,
    fun _ h => h, fun _ _ a h => ⟨a, rfl, h⟩⟩

theorem relabel_holds {V : List Nat} {w : LVal} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) (φ : QF)
    (hφ : ∀ x ∈ φ.names, x ∈ V) : φ.holds Pc (relabel κ G) w ↔ φ.holds Pf G w :=
  ((relabel_cover ok hG).holds hG.edges w φ hφ).symm

end Relabel

def P0 : Pres := ⟨[1, 2, 3], [(3, 2)], [2, 3], [], [], [(1, 2)], [], []⟩
def P1 : Pres := ⟨[1, 2, 3, 4, 5], [(3, 2), (4, 3), (5, 3)], [2, 3, 4, 5], [], [], [(1, 2)], [], []⟩
def V0 : List Nat := [1, 2, 3]
def k10 : Nat → Nat := fun o => if o = 4 ∨ o = 5 then 3 else o

def K : Coarsening P1 P0 := Coarsening.ofCheck k10 (by decide)

theorem multiSection : MultiSection K (fun o => if o = 3 then [4, 5] else [o]) [] := by decide

theorem full_split_fields (p q : QF) (hp : ∀ x ∈ p.names, x ∈ V0) (hq : ∀ x ∈ q.names, x ∈ V0) :
    qField P1 p q = qField P0 p q :=
  multiSection.qField_eq (by decide) hp hq

/-! ## The same pair in the language of bound leaves

The equality atom of `Form.LeafClaim.Claim` distinguishes two leaves of `3` without naming `4` or `5`. -/

open LeafClaim

def atLeastTwo : Claim := .ex 0 3 (.ex 1 3 (.not (.same 0 1)))

theorem atLeastTwo_iff (P : Pres) (G : Comp) :
    Claim.holds P G Env.empty atLeastTwo ↔
      ∃ a ∈ G.leaves, P.den G 3 a ∧ ∃ b ∈ G.leaves, P.den G 3 b ∧ a ≠ b := by
  simp [Claim.holds,atLeastTwo,PF.holds,leafOf,Function.update, and_assoc]
  grind

def oneConnector : Comp :=
  ⟨[1,100], fun a => if a = 1 then some 1 else if a = 100 then some 3 else none, [(1,100)]⟩

def twoConnectors : Comp :=
  ⟨[1,100,101], fun a => if a = 1 then some 1 else if a = 100 ∨ a = 101 then some 3 else none, [(1,100)]⟩

theorem coarse_both_counts :
    (∃ G, P0.Completes G ∧ Claim.holds P0 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ ¬ Claim.holds P0 G Env.empty atLeastTwo) := by
  constructor
  · refine ⟨twoConnectors, (P0.completesB_iff _).mp (by decide), (atLeastTwo_iff _ _).mpr ?_⟩
    exact ⟨100,by decide,(P0.denB_iff).mp (by decide),101,by decide,(P0.denB_iff).mp (by decide),by decide⟩
  · refine ⟨oneConnector, (P0.completesB_iff _).mp (by decide), ?_⟩
    rw [atLeastTwo_iff]
    rintro ⟨a,ha,hd,b,hb,he,hn⟩
    have unique : ∀ z ∈ oneConnector.leaves, P0.denB oneConnector 3 z = true → z = 100 := by decide
    exact hn ((unique a ha (P0.denB_iff.mpr hd)).trans (unique b hb (P0.denB_iff.mpr he)).symm)

theorem fine_needs_two {G : Comp} (hG : P1.Completes G) : Claim.holds P1 G Env.empty atLeastTwo := by
  obtain ⟨a,ha,oa,hoa,h4⟩ := hG.pres 4 (by decide) (by decide)
  obtain ⟨b,hb,ob,hob,h5⟩ := hG.pres 5 (by decide) (by decide)
  have own4 : ∀ z ∈ P1.holders, 4 ∈ P1.ups z → z = 4 := by decide
  have own5 : ∀ z ∈ P1.holders, 5 ∈ P1.ups z → z = 5 := by decide
  obtain rfl := own4 _ (P1.mem_holders.mpr (hG.own a ha oa hoa).1) h4
  obtain rfl := own5 _ (P1.mem_holders.mpr (hG.own b hb ob hob).1) h5
  refine (atLeastTwo_iff _ _).mpr ⟨a, ha, ⟨4,hoa,by decide⟩, b, hb, ⟨5,hob,by decide⟩, ?_⟩
  intro hab
  subst b
  simp_all

theorem native_separates_full_split :
    (∃ G, P1.Completes G) ∧ (∀ G, P1.Completes G → Claim.holds P1 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ Claim.holds P0 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ ¬ Claim.holds P0 G Env.empty atLeastTwo) := by
  exact ⟨⟨⟨[1, 4, 5], some, [(1, 4)]⟩, (P1.completesB_iff _).1 (by decide)⟩, fun _ h => fine_needs_two h,
    coarse_both_counts⟩

end Cascade.Organization.Redescription.LeafSplit
