import Cascade.Reorganization
import CascadeMemory.FinHigraph.AtomsOfMeanings
import CascadeMemory.Reference.Locality.AtomMaps

/-!
# A directional refinement of organizations

`Refines O O' g` says that `O'` keeps the blobs of `O`, containment among them and constituency of the old bearers, all
along `g`, and that every new blob lies beneath an old atomic place.  It says nothing about orthogonality, component
labels or edges: changing these alone gives a refinement for any organization, hence in both directions
(`sameParts_premises`).  It need not keep membership (`refines_not_member`).

Five further premises on the map `g` keep the other organizational atoms: no new orthogonality beneath old atomic places
(`NoNewOrthogonality`), and old compound places keep their immediate parts (`KeepsChildren`, or as sets
`KeepsChildrenSet`), their orthogonality status (`KeepsPartitioned`) and their component labels (`KeepsLabels`), and no
edge is added or removed (`NoNewEdges`).  In the names of the examples `furnace_only_E1_fails`, `E2_does_work`,
`E3_does_work`, `E4_does_work` and `E5_does_work` they are numbered in this order.  `KeepsChildrenSet` gives the forward
half of `Refines.contain` (`keepsChildren_contain_forth`).

If no law reads the organization, a formula keeps its meaning when the correspondence holds for constituency and for
each further kind of organizational atom that occurs in the formula (`fsem_org`).
-/

namespace Cascade.Reorganization.Refinement
open FinHigraph Reference

/-! ## Generic lemmas on meanings -/

theorem mem_of_constituent_atomic {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) {x : Fin n}
    {b : Nat} (hx : H.sub x = []) (h : ConstituentOf H μ x b) : b ∈ μ x := by
  obtain ⟨a, ha, _, hb⟩ := h
  rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, _⟩
  · exact hb
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

/-! ## The directional notion -/

/-- The bearers placed somewhere in `O` (the old bearers). -/
def OldBearer (O : Org) (b : Nat) : Prop := ∃ X : Fin O.n, ConstituentOf O.H O.μ X b

/-- `g` on old blobs, as a map of blob symbols. -/
def gF {O O' : Org} (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) (X : Fin O.n) : Fin O'.n :=
  ⟨g X, hr X X.2⟩

/-- Directional refinement: `g` embeds the old blobs injectively, sends out-of-range indices out of range,
preserves and reflects (reflexive) containment among old blobs, keeps every old bearer a
constituent of exactly the images of the old blobs it was a constituent of, and every blob of
`O'` that is not an image lies strictly beneath the image of an old *atomic* blob. -/
structure Refines (O O' : Org) (g : Nat → Nat) : Prop where
  range : ∀ X, X < O.n → g X < O'.n
  out : ∀ X, O.n ≤ X → O'.n ≤ g X
  inj : ∀ X Y, X < O.n → Y < O.n → g X = g Y → X = Y
  contain : ∀ X Y : Fin O.n, O.H.SubStar X Y ↔ O'.H.SubStar (gF g range X) (gF g range Y)
  const : ConstituencyCorrespondence O O' g (OldBearer O)
  newBeneath : ∀ Y : Fin O'.n, (∀ X : Fin O.n, g X ≠ Y.val) →
    ∃ X : Fin O.n, O.H.sub X = [] ∧ O'.H.SubPlus (gF g range X) Y

/-- Membership correspondence on `bs`, the analogue of `ConstituencyCorrespondence` for
`member` atoms (`OrdMeans … (.atom b)`). -/
def MemberCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X b, bs b →
    ((∃ h : g X < O'.n, OrdMeans O'.H O'.μ ⟨g X, h⟩ (.atom b)) ↔
      (∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)))

/-! ## The orthogonal decomposition of the furnace is a refinement -/

theorem oldBearer_O1 (b : Nat) : OldBearer O1 b ↔ b = 0 := by
  constructor
  · rintro ⟨X, hX⟩
    have h := (O1.mem_constSet (O1.acyclic_of_wellFormed furnace_checks.1) X b).mpr hX
    fin_cases X <;> simpa [O1, Org.constSet, FinHigraph.desc, FinHigraph.descF, FinHigraph.mk'] using h
  · rintro rfl
    exact ⟨⟨1, by decide⟩, (O1.mem_constSet (O1.acyclic_of_wellFormed furnace_checks.1) _ 0).mp (by decide)⟩

theorem furnace_constituency_pi :
    ConstituencyCorrespondence O1 O2π (keepBlobs 2 6) (OldBearer O1) := by
  intro X b hb
  rw [oldBearer_O1] at hb
  subst hb
  rw [constituent_iff_constSet O2π furnace_checks.2.2.1, constituent_iff_constSet O1 furnace_checks.1]
  rcases Nat.lt_or_ge X 2 with hX | hX
  · interval_cases X <;> decide
  · have hg : keepBlobs 2 6 X = X + 6 := by simp [keepBlobs]; omega
    rw [hg]
    exact ⟨fun ⟨h, _⟩ => absurd h (by simp [O2π]), fun ⟨h, _⟩ => absurd h (by simp [O1]; omega)⟩

theorem keepBlobs_lt {n n' : ℕ} (h : n ≤ n') : ∀ X, X < n → keepBlobs n n' X < n' :=
  fun X hX => by simp [keepBlobs, hX]; omega

theorem keepBlobs_out {n n' : ℕ} : ∀ X, n ≤ X → n' ≤ keepBlobs n n' X := fun X hX => by simp [keepBlobs, not_lt.2 hX]

theorem keepBlobs_injective {n n' : ℕ} (h : n ≤ n') : Function.Injective (keepBlobs n n') := fun X Y e => by
  unfold keepBlobs at e; split_ifs at e <;> omega

theorem furnace_refines : Refines O1 O2π (keepBlobs 2 6) := by
  have hc1 := O1.acyclic_of_wellFormed furnace_checks.1
  have hc2 := O2π.acyclic_of_wellFormed furnace_checks.2.2.1
  refine ⟨keepBlobs_lt (by decide), keepBlobs_out, fun _ _ _ _ h => keepBlobs_injective (by decide) h, ?_,
    furnace_constituency_pi, ?_⟩
  · intro X Y
    rw [O1.H.subStar_iff_mem_desc hc1, O2π.H.subStar_iff_mem_desc hc2]
    fin_cases X <;> fin_cases Y <;> decide
  · intro Y hY
    refine ⟨⟨1, by decide⟩, by decide, ?_⟩
    fin_cases Y
    · exact absurd rfl (hY ⟨0, by decide⟩)
    · exact absurd rfl (hY ⟨1, by decide⟩)
    all_goals exact Relation.TransGen.single (by unfold FinHigraph.SubRel gF; decide)

theorem refines_not_member :
    Refines O1 O2π (keepBlobs 2 6) ∧ OldBearer O1 0 ∧
      OrdMeans O1.H O1.μ ⟨1, by decide⟩ (.atom 0) ∧
      ¬ OrdMeans O2π.H O2π.μ ⟨keepBlobs 2 6 1, by decide⟩ (.atom 0) ∧
      ¬ (∀ O O' g, Refines O O' g → MemberCorrespondence O O' g (OldBearer O)) := by
  have hc1 := O1.acyclic_of_wellFormed furnace_checks.1
  have hc2 := O2π.acyclic_of_wellFormed furnace_checks.2.2.1
  have m1 : OrdMeans O1.H O1.μ ⟨1, by decide⟩ (.atom 0) :=
    (O1.memAtom_iff hc1 _ 0).mp furnace_member_changes.1
  have m2 : ¬ OrdMeans O2π.H O2π.μ ⟨keepBlobs 2 6 1, by decide⟩ (.atom 0) := by
    intro h
    have := (O2π.memAtom_iff hc2 ⟨1, by decide⟩ 0).mpr h
    rw [furnace_member_changes.2.2.1] at this; cases this
  refine ⟨furnace_refines, (oldBearer_O1 0).mpr rfl, m1, m2, fun hall => ?_⟩
  have := (hall _ _ _ furnace_refines 1 0 ((oldBearer_O1 0).mpr rfl)).mpr ⟨by decide, m1⟩
  obtain ⟨_, h⟩ := this
  exact m2 h

/-! ## Extra premises, and membership preservation -/

section premises
variable (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n)

/-- No new orthogonality beneath an old atomic place: every blob of `O'` at or below the
image of an old atomic blob is unpartitioned. -/
def NoNewOrthogonality : Prop :=
  ∀ X : Fin O.n, O.H.sub X = [] → ∀ y, O'.H.SubStar (gF g hr X) y → O'.H.partitioned y = false

/-- Old compound places keep their immediate parts, in the same order: no new child of an old compound blob. -/
def KeepsChildren : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.sub (gF g hr X) = (O.H.sub X).map (gF g hr)

/-- Old compound places keep their orthogonality status (partitioned or not). -/
def KeepsPartitioned : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.partitioned (gF g hr X) = O.H.partitioned X

/-- Old compound places keep their component labels. -/
def KeepsLabels : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → ∀ Y ∈ O.H.sub X, O'.H.comp (gF g hr X) (gF g hr Y) = O.H.comp X Y

/-- Old compound places keep their set of immediate parts: `KeepsChildren` without the order and multiplicity of the
list. -/
def KeepsChildrenSet : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → ∀ y, y ∈ O'.H.sub (gF g hr X) ↔ ∃ Y ∈ O.H.sub X, y = gF g hr Y

end premises

theorem keepsChildrenSet_of {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildren O O' g hr) : KeepsChildrenSet O O' g hr := by
  intro X hX y
  rw [h2 X hX, List.mem_map]
  exact ⟨fun ⟨Y, hY, e⟩ => ⟨Y, hY, e.symm⟩, fun ⟨Y, hY, e⟩ => ⟨Y, hY, e.symm⟩⟩

theorem keepsChildren_contain_forth {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}
    (h2 : KeepsChildrenSet O O' g hr) {X Y : Fin O.n} (h : O.H.SubStar X Y) :
    O'.H.SubStar (gF g hr X) (gF g hr Y) := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hz ih => exact .tail ih ((h2 y (List.ne_nil_of_mem hz) _).2 ⟨z, hz, rfl⟩)

section member
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n} {bs : Nat → Prop}

theorem cc_fin (hcc : ConstituencyCorrespondence O O' g bs) (X : Fin O.n) {b : Nat} (hb : bs b) :
    ConstituentOf O'.H O'.μ (gF g hr X) b ↔ ConstituentOf O.H O.μ X b := by
  have := hcc X.val b hb
  exact ⟨fun h => by obtain ⟨_, h'⟩ := this.mp ⟨hr X X.2, h⟩; exact h',
    fun h => by obtain ⟨_, h'⟩ := this.mpr ⟨X.2, h⟩; exact h'⟩

theorem member_back_atomic (hcc : ConstituencyCorrespondence O O' g bs) {X : Fin O.n}
    (hX : O.H.sub X = []) {b : Nat} (hb : bs b) (h : OrdMeans O'.H O'.μ (gF g hr X) (.atom b)) :
    OrdMeans O.H O.μ X (.atom b) :=
  OrdMeans.atom hX (mem_of_constituent_atomic O.H O.μ hX
    ((cc_fin hcc X hb).mp (constituent_of_means_atom O'.H O'.μ h)))

theorem member_back (hcc : ConstituencyCorrespondence O O' g bs)
    (h2 : KeepsChildrenSet O O' g hr) (h3 : KeepsPartitioned O O' g hr) (X : Fin O.n) {b : Nat}
    (hb : bs b) (h : OrdMeans O'.H O'.μ (gF g hr X) (.atom b)) : OrdMeans O.H O.μ X (.atom b) := by
  suffices key : ∀ Y (v : Value Nat), OrdMeans O'.H O'.μ Y v → ∀ b, v = .atom b → bs b →
      ∀ X : Fin O.n, Y = gF g hr X → OrdMeans O.H O.μ X (.atom b) from key _ _ h b rfl hb X rfl
  intro Y v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | @atom y d hs hd =>
    intro b e hb X hY
    cases e
    subst hY
    by_cases hX : O.H.sub X = []
    · exact member_back_atomic hcc hX hb (OrdMeans.atom hs hd)
    · obtain ⟨Z, hZ⟩ := List.exists_mem_of_ne_nil _ hX
      have := (h2 X hX _).mpr ⟨Z, hZ, rfl⟩
      rw [hs] at this; cases this
  | @union y z v hne hpf hz hv' ih =>
    intro b e hb X hY
    subst hY e
    by_cases hX : O.H.sub X = []
    · exact member_back_atomic hcc hX hb (OrdMeans.union hne hpf hz hv')
    · obtain ⟨Z, hZ, rfl⟩ := (h2 X hX _).mp hz
      exact OrdMeans.union hX (by rw [← h3 X hX]; exact hpf) hZ (ih b rfl hb Z rfl)
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

end member

/-! ## Components and reachability -/

/-- Correspondence for `inComponent` atoms on `bs` (the `fsem` clause, blob renamed, label kept). -/
def InComponentCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X c b, bs b →
    ((∃ h : g X < O'.n, O'.H.partitioned ⟨g X, h⟩ = true ∧
        ∃ y ∈ O'.H.component ⟨g X, h⟩ c, ConstituentOf O'.H O'.μ y b) ↔
      (∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
        ∃ y ∈ O.H.component ⟨X, h⟩ c, ConstituentOf O.H O.μ y b))

/-- Correspondence for `reaches` atoms on `bs` (the `fsem` clause, target blob renamed). -/
def ReachCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ Y ℓ b, bs b →
    ((∃ hY : g Y < O'.n, ∃ y a : Fin O'.n, O'.H.sub y = [] ∧ b ∈ O'.μ y ∧
        O'.H.SubStar a y ∧ ∃ k ≤ ℓ, O'.H.Walk k a ⟨g Y, hY⟩) ↔
      (∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
        O.H.SubStar a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩))

/-- The edges of `O'` are exactly the images of the edges of `O`.  This excludes any added or removed edge, also one
between two old atomic places or one among new blobs. -/
def NoNewEdges (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) : Prop :=
  ∀ u v : Fin O'.n, (u, v) ∈ O'.H.edge ↔
    ∃ x y : Fin O.n, (x, y) ∈ O.H.edge ∧ u = gF g hr x ∧ v = gF g hr y

/-! ## Formulas, by the atoms allowed -/

/-- The formulas whose organizational atoms are `constituent` atoms, plus `member` atoms if `m`,
`inComponent` atoms if `ic`, `reaches` atoms if `r`. -/
def _root_.Cascade.Fml.orgOK (m ic r : Bool) : Fml → Bool
  | .member _ _ => m
  | .inComponent _ _ _ => ic
  | .reaches _ _ _ => r
  | .not p => p.orgOK m ic r
  | .and p q => p.orgOK m ic r && q.orgOK m ic r
  | .or p q => p.orgOK m ic r && q.orgOK m ic r
  | .allQ κ p => κ.orgOK m ic r && p.orgOK m ic r
  | .someQ κ p => κ.orgOK m ic r && p.orgOK m ic r
  | _ => true

/-- Rename the blobs of every organizational atom (component labels and lengths kept). -/
def _root_.Cascade.Fml.mapOrg (g : Nat → Nat) : Fml → Fml
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (p.mapOrg g)
  | .and p q => .and (p.mapOrg g) (q.mapOrg g)
  | .or p q => .or (p.mapOrg g) (q.mapOrg g)
  | .denotes t => .denotes t
  | .exists_ b => .exists_ b
  | .refIs t b => .refIs t b
  | .coref t u => .coref t u
  | .attrIs a t v => .attrIs a t v
  | .constituent X t => .constituent (g X) t
  | .member X t => .member (g X) t
  | .inComponent X c t => .inComponent (g X) c t
  | .reaches t Y ℓ => .reaches t (g Y) ℓ
  | .law i args => .law i args
  | .allQ κ p => .allQ (κ.mapOrg g) (p.mapOrg g)
  | .someQ κ p => .someQ (κ.mapOrg g) (p.mapOrg g)

theorem mapOrg_orgFree (g : Nat → Nat) (φ : Fml) (h : φ.orgFree = true) : φ.mapOrg g = φ := by
  induction φ <;> simp_all [Fml.orgFree, Fml.mapOrg]

theorem atomwise_orgOK {m ic r : Bool} (φ : Fml) (h : φ.orgOK m ic r = true) :
    Atomwise (fun a => a.orgOK m ic r = true) φ := by
  induction φ <;> simp_all [Atomwise, Fml.orgOK]

theorem orgOK_of_orgFree {m ic r : Bool} (φ : Fml) (h : φ.orgFree = true) : φ.orgOK m ic r = true := by
  induction φ <;> simp_all [Fml.orgFree, Fml.orgOK]

theorem fsem_org (I I' : Input) (hn : I'.nDesc = I.nDesc) (g : Nat → Nat) (bs : Nat → Prop)
    (m ic r : Bool) (hcc : ConstituencyCorrespondence I.org I'.org g bs)
    (hm : m = true → MemberCorrespondence I.org I'.org g bs)
    (hic : ic = true → InComponentCorrespondence I.org I'.org g bs)
    (hrc : r = true → ReachCorrespondence I.org I'.org g bs)
    (W : World) (hW : ∀ d b, W.ref d = some b → bs b)
    (L : List Law) (env : List Nat) (φ : Fml) (hL : LawsOrgFree L) (h : φ.orgOK m ic r = true) :
    fsem I' W L env (φ.mapOrg g) ↔ fsem I W L env φ := by
  have e : L.map (fun lw => { lw with body := lw.body.mapOrg g }) = L :=
    (List.map_congr_left fun lw hl => by simp [mapOrg_orgFree g _ (hL lw hl)]).trans (List.map_id L)
  rw [_root_.Organization.Atoms.fsem_iff_fsemA, _root_.Organization.Atoms.fsem_iff_fsemA, hn]
  conv_lhs => rw [← e]
  refine fsemA_atomMap (T := (·.mapOrg g)) (D := Eq) {} (fun _ => rfl) (fun a ha hP env env' he L L' => ?_) L env env φ
    (fun _ _ _ lw hl => atomwise_orgOK _ (orgOK_of_orgFree _ (hL lw hl))) (fun _ => rfl) (atomwise_orgOK φ h)
  cases a <;> simp only [Atomic] at ha <;> simp only [Fml.mapOrg, fsemA, he]
  case constituent X t => exact exists_congr fun b => and_congr_right fun hb => hcc X b (hW _ b hb)
  case member X t => exact exists_congr fun b => and_congr_right fun hb => hm hP X b (hW _ b hb)
  case inComponent X c t => exact exists_congr fun b => and_congr_right fun hb => hic hP X c b (hW _ b hb)
  case reaches t Y l => exact exists_congr fun b => and_congr_right fun hb => hrc hP Y l b (hW _ b hb)

/-! ## Checking the premises on finite examples -/

section checks
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n}

theorem oldBearer_mem (hc : O.H.acyclicCheck = true) (l : List Nat)
    (h : ∀ X : Fin O.n, ∀ b ∈ O.constSet X, b ∈ l) {b : Nat} (hb : OldBearer O b) : b ∈ l := by
  obtain ⟨X, hX⟩ := hb
  exact h X b ((O.mem_constSet hc X b).mpr hX)

theorem cc_of_check (hc : O.H.acyclicCheck = true) (hc' : O'.H.acyclicCheck = true)
    (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (l : List Nat) {bs : Nat → Prop} (hbs : ∀ b, bs b → b ∈ l)
    (h : ∀ X : Fin O.n, ∀ b ∈ l, (b ∈ O'.constSet (gF g hr X) ↔ b ∈ O.constSet X)) :
    ConstituencyCorrespondence O O' g bs := by
  intro X b hb
  by_cases hX : X < O.n
  · have := h ⟨X, hX⟩ b (hbs b hb)
    rw [O'.mem_constSet hc', O.mem_constSet hc] at this
    exact ⟨fun ⟨_, h'⟩ => ⟨hX, this.mp h'⟩, fun ⟨_, h'⟩ => ⟨hr X hX, this.mpr h'⟩⟩
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

theorem contain_of_check (hc : O.H.acyclicCheck = true) (hc' : O'.H.acyclicCheck = true)
    (h : ∀ X Y : Fin O.n, (Y ∈ X :: O.H.desc X ↔ gF g hr Y ∈ gF g hr X :: O'.H.desc (gF g hr X))) :
    ∀ X Y : Fin O.n, O.H.SubStar X Y ↔ O'.H.SubStar (gF g hr X) (gF g hr Y) := by
  intro X Y
  rw [O.H.subStar_iff_mem_desc hc, O'.H.subStar_iff_mem_desc hc']
  exact h X Y

theorem noNewOrth_of_check (hc' : O'.H.acyclicCheck = true)
    (h : ∀ X : Fin O.n, O.H.sub X = [] → ∀ y ∈ gF g hr X :: O'.H.desc (gF g hr X),
      O'.H.partitioned y = false) : NoNewOrthogonality O O' g hr := by
  intro X hX y hy
  exact h X hX y ((O'.H.subStar_iff_mem_desc hc' _ _).mp hy)

end checks

theorem subStar_atomic {n : Nat} {H : FinHigraph n} {x y : Fin n} (hx : H.sub x = [])
    (h : H.SubStar x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, _⟩
  · rfl
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

theorem sameParts_premises (O : Org) (H' : FinHigraph O.n) (hs : H'.sub = O.H.sub) :
    Refines O ⟨O.n, H', O.μ⟩ id ∧
      NoNewOrthogonality O ⟨O.n, H', O.μ⟩ id (fun _ h => h) ∧
      KeepsChildren O ⟨O.n, H', O.μ⟩ id (fun _ h => h) := by
  have hrel : H'.SubRel = O.H.SubRel := by funext a c; simp [FinHigraph.SubRel, hs]
  have hR : Refines O ⟨O.n, H', O.μ⟩ id := by
    refine ⟨fun X h => h, fun X h => h, fun X Y _ _ h => h, ?_, ?_, ?_⟩
    · intro X Y
      show O.H.SubStar X Y ↔ H'.SubStar X Y
      simp only [FinHigraph.SubStar, hrel]
    · intro X b _
      exact exists_congr fun h => constituent_pi_blind O.H O.μ H' hs ⟨X, h⟩ b
    · intro Y hY
      exact absurd rfl (hY Y)
  refine ⟨hR, ?_, ?_⟩
  · intro X hX y hy
    have hX' : H'.sub X = [] := by rw [hs]; exact hX
    have := subStar_atomic hX' hy
    subst this
    exact H'.partitioned_false_of_sub_nil hX'
  · intro X _
    show H'.sub X = (O.H.sub X).map (fun Y => (⟨Y.val, _⟩ : Fin O.n))
    simp [hs]

/-! ## An example without `NoNewOrthogonality` -/

theorem furnace_only_E1_fails :
    KeepsChildren O1 O2π (keepBlobs 2 6) (keepBlobs_lt (by decide)) ∧
    KeepsPartitioned O1 O2π (keepBlobs 2 6) (keepBlobs_lt (by decide)) ∧
    KeepsLabels O1 O2π (keepBlobs 2 6) (keepBlobs_lt (by decide)) ∧
    NoNewEdges O1 O2π (keepBlobs 2 6) (keepBlobs_lt (by decide)) ∧
    ¬ NoNewOrthogonality O1 O2π (keepBlobs 2 6) (keepBlobs_lt (by decide)) ∧
    ¬ MemberCorrespondence O1 O2π (keepBlobs 2 6) (OldBearer O1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
  · intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
  · intro X hX Y hY; fin_cases X
    · fin_cases Y <;> decide
    · exact absurd (by decide) hX
  · intro u v
    constructor
    · intro h; cases h
    · rintro ⟨x, y, h, _⟩; cases h
  · intro h
    have := h ⟨1, by decide⟩ (by decide) ⟨keepBlobs 2 6 1, by decide⟩ Relation.ReflTransGen.refl
    revert this; decide
  · obtain ⟨_, hb, m1, m2, _⟩ := refines_not_member
    obtain ⟨_, h'⟩ := (h 1 0 hb).mpr ⟨by decide, m1⟩
    exact m2 h'

end Cascade.Reorganization.Refinement
