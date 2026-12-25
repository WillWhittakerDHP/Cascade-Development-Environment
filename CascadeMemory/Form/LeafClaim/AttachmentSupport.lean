import Form.Check
import Form.Witness
import Form.LeafClaim

/-!
# Features read from the leaves of a holder

`Support` says that some leaf of a referent has a feature, `Remainder` that some leaf owned directly by a holder has
it. If a presentation has a completion, the reading given by any flags on its holders is the support reading of the
greatest completion with some feature valuation (`top_all_support`, `unrestricted_flag_family`); on a supplied
completion the flags are the direct reading of some valuation only if each flagged holder owns a leaf
(`fixed_graph_flags_iff`). A set `K` of feature profiles contains, for each finite list of its members, one member with
exactly their features if and only if it contains the empty profile and all unions of two members (`one_profile_iff`).
That a holder exists does not give it a leaf of its own (`existence_does_not_supply_remainder`), and in the example no
formula of `Form.Lf` tells the difference, while a claim with a bound leaf does (`legacy_formula_agreement`,
`native_leaf_separates`).
-/
set_option autoImplicit true
namespace Cascade.Form.LeafClaim.AttachmentSupport
open _root_.Form

def Direct (G : Comp) (h ℓ : Nat) : Prop := ℓ ∈ G.leaves ∧ G.owner ℓ = some h
def Remainder (G : Comp) (w : F → Nat → Prop) (a : F) (h : Nat) : Prop :=
  ∃ ℓ, Direct G h ℓ ∧ w a ℓ
def Support (P : Pres) (G : Comp) (w : F → Nat → Prop) (a : F) (x : Nat) : Prop :=
  ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ w a ℓ

theorem fixed_graph_flags_iff (G : Comp) (flags : F → Nat → Prop) :
    (∃ w, ∀ a h, Remainder G w a h ↔ flags a h) ↔
      ∀ a h, flags a h → ∃ ℓ, Direct G h ℓ := by
  constructor
  · rintro ⟨w, hw⟩ a h hf
    obtain ⟨ℓ, hℓ, _⟩ := (hw a h).2 hf
    exact ⟨ℓ, hℓ⟩
  · intro occ
    refine ⟨fun a ℓ => ∃ h, G.owner ℓ = some h ∧ flags a h, ?_⟩
    intro a h
    constructor
    · rintro ⟨ℓ, ⟨_, hh⟩, k, hk, hf⟩
      have he : h = k := Option.some.inj (hh.symm.trans hk)
      exact he ▸ hf
    · intro hf
      obtain ⟨ℓ, hℓ⟩ := occ a h hf
      exact ⟨ℓ, hℓ, h, hℓ.2, hf⟩

theorem top_all_support (P : Pres) (G : Comp) (hG : P.Completes G) (w : F → Nat → Prop) :
    P.Completes P.top ∧ ∃ wt, ∀ a x, Support P P.top wt a x ↔ Support P G w a x := by
  obtain ⟨h₁, h₂⟩ := P.nonempty_iff.mp ⟨G, hG⟩
  refine ⟨P.top_completes h₁ h₂, Remainder G w, ?_⟩
  intro a x
  constructor
  · rintro ⟨h, _, ht, ℓ, ⟨hℓ, ho⟩, hw⟩
    exact ⟨ℓ, hℓ, ⟨h, ho, (P.den_top.mp ht).2⟩, hw⟩
  · rintro ⟨ℓ, hℓ, ⟨h, ho, hx⟩, hw⟩
    have hh := P.mem_holders.mpr (hG.own ℓ hℓ h ho).1
    exact ⟨h, List.mem_append_left _ hh, P.den_top.mpr ⟨hh, hx⟩, ℓ, ⟨hℓ, ho⟩, hw⟩

/-- Some holder within `x` carries the flag `a`. -/
def flagReading (P : Pres) (bits : F → Nat → Prop) (a : F) (x : Nat) : Prop :=
  ∃ h ∈ P.holders, x ∈ P.ups h ∧ bits a h

private theorem top_reads_flags (P : Pres) (bits : F → Nat → Prop) :
    Support P P.top bits = flagReading P bits := by
  funext a x
  apply propext
  constructor
  · rintro ⟨h, _, hd, hb⟩
    exact ⟨h, (P.den_top.mp hd).1, (P.den_top.mp hd).2, hb⟩
  · rintro ⟨h, hh, hx, hb⟩
    exact ⟨h, List.mem_append_left _ hh, P.den_top.mpr ⟨hh,hx⟩, hb⟩

theorem unrestricted_flag_family (P : Pres) (Q : (F → Nat → Prop) → Prop) :
    (∃ G w, P.Completes G ∧ Q (Support P G w)) ↔
      (∃ G, P.Completes G) ∧ ∃ bits, Q (flagReading P bits) := by
  constructor
  · rintro ⟨G, w, hG, hQ⟩
    obtain ⟨_, wt, hw⟩ := top_all_support P G hG w
    refine ⟨⟨G,hG⟩, wt, ?_⟩
    have he : Support P P.top wt = Support P G w :=
      funext fun a => funext fun x => propext (hw a x)
    rwa [← top_reads_flags P wt, he]
  · rintro ⟨hP, bits, hQ⟩
    obtain ⟨ha,hb⟩ := P.nonempty_iff.mp hP
    exact ⟨P.top, bits, P.top_completes ha hb, (top_reads_flags P bits) ▸ hQ⟩

/-- Union of a finite list of portion profiles. -/
def combined {F : Type*} : List (Set F) → Set F
  | [] => ∅
  | p :: ps => p ∪ combined ps

theorem one_profile_iff {F : Type*} (K : Set (Set F)) :
    (∀ ps : List (Set F), (∀ p ∈ ps, p ∈ K) →
      ∃ q ∈ K, ∀ a, a ∈ q ↔ a ∈ combined ps) ↔
    ∅ ∈ K ∧ ∀ p ∈ K, ∀ q ∈ K, p ∪ q ∈ K := by
  constructor
  · intro collapse
    have closed : ∀ ps : List (Set F), (∀ p ∈ ps, p ∈ K) → combined ps ∈ K := by
      intro ps hp
      obtain ⟨q, hq, he⟩ := collapse ps hp
      rwa [← Set.ext he]
    constructor
    · exact closed [] (by simp)
    · intro p hp q hq
      simpa [combined] using closed [p,q] (by simpa using And.intro hp hq)
  · rintro ⟨hzero, hunion⟩ ps hp
    refine ⟨combined ps, ?_, fun _ => Iff.rfl⟩
    induction ps with
    | nil => exact hzero
    | cons p ps ih =>
      exact hunion p (hp p (by simp)) (combined ps)
        (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-! Both graphs have an open holder 1 and one existing child 2. Only the second graph
also has a directly owned leaf of 1. No edge or valuation atom distinguishes the two. -/
def fixture : Pres := ⟨[1,2], [(2,1)], [1], [], [], [], [], []⟩
def childOnly : Comp := ⟨[2], fun ℓ => if ℓ = 2 then some 2 else none, []⟩
def withRemainder : Comp := ⟨[2,3], fun ℓ => if ℓ = 2 then some 2 else if ℓ = 3 then some 1 else none, []⟩

theorem fixture_admitted : fixture.Completes childOnly ∧ fixture.Completes withRemainder :=
  ⟨(fixture.completesB_iff _).mp (by decide), (fixture.completesB_iff _).mp (by decide)⟩

theorem existence_does_not_supply_remainder :
    fixture.Exists childOnly 1 ∧ ¬ ∃ ℓ, Direct childOnly 1 ℓ := by
  constructor
  · exact ⟨2, by decide, 2, by decide, by decide⟩
  · simp [Direct, childOnly]

private theorem empty_route (S T : Nat → Prop) (k : Nat) : ¬ RouteP [] S T k := by
  rintro ⟨a,b,n,_,_,hn,_,walk⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨_, he⟩ := walk.src_mem
    simp at he

private theorem same_exists (x : Nat) :
    fixture.Exists childOnly x ↔ fixture.Exists withRemainder x := by
  have up1 : fixture.ups 1 = [1] := by decide
  have up2 : fixture.ups 2 = [2,1] := by decide
  simp [Pres.Exists, Pres.den, childOnly, withRemainder, up1, up2]

theorem legacy_formula_agreement (v : Val) (φ : Lf) :
    φ.holds fixture childOnly v ↔ φ.holds fixture withRemainder v := by
  induction φ with
  | tt | ff => rfl
  | atom a =>
    cases a with
    | route S T k => exact iff_of_false (empty_route _ _ _) (empty_route _ _ _)
    | ex x => exact same_exists x
    | attr | mem | prop | slot => rfl
  | not _ h => exact not_congr h
  | and _ _ h₁ h₂ => exact and_congr h₁ h₂
  | or _ _ h₁ h₂ => exact or_congr h₁ h₂

open _root_.Form.LeafClaim

def namedRemainder : Claim := .ex 0 1 (.not (.within 0 2))

theorem native_leaf_separates :
    namedRemainder.eval fixture childOnly Env.empty = false ∧
    namedRemainder.eval fixture withRemainder Env.empty = «true» := by decide

end Cascade.Form.LeafClaim.AttachmentSupport
