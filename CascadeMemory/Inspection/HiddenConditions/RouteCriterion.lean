import CascadeMemory.Assembly.Surgery.DifunctionalComponents
import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# When a list of monitored routes detects every leak

A route is identified by its set of required passing members.  With every passing set admitted, the monitored routes
detect every leak exactly when each full route contains a monitored one (`route_implication_iff`); on an admitted family
the condition is asked only at the admitted passing sets (`relative_detection_iff`), and there one of two incomparable
routes can suffice (`correlated_routes`).

For the organizations of `Inspection/HiddenConditions/SealAndCheckValve.lean`, every set of parts is the passing set of
some charged inside (`charged_realizes`), which gives the criterion for lists of routes (`charged_coverage_iff`).

With an act on the exterior side that the inside permits or not, and a reading that is a function of the inside, some
interface amalgamates iff any two insides with one reading that share a permitted record permit the same records with
that reading (`exists_exterior_iff`); on the records with one act the reading is such an interface (`amalg_actCut`).
With the test act of the drain model on the exterior side, some interface amalgamates the family exactly when no charged
inside isolates (`some_exterior_interface_iff`), that is when the organization lists an empty route
(`outside_interface_iff_empty_route`).  The whole condition under `orgOut` is no disjunction of part predicates
(`whole_not_unary_or`); that it is no conjunction is `SealAndCheckValve.isolates_not_partwise`.  `later_answer_iff`
gives the possible later answers of an inside when the trap loses at most one unit.
-/

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

open SealAndCheckValve Cascade.Assembly

/-- Some listed route is entirely passing. -/
def leaks {P : Type*} (routes : Set (Set P)) (passing : Set P) : Prop :=
  ∃ r ∈ routes, r ⊆ passing

theorem route_implication_iff {P : Type*} (full seen : Set (Set P)) :
    (∀ w, leaks full w → leaks seen w) ↔ ∀ r ∈ full, ∃ s ∈ seen, s ⊆ r := by
  constructor
  · intro h r hr
    exact h r ⟨r, hr, Set.Subset.rfl⟩
  · rintro h w ⟨r, hr, hrw⟩
    obtain ⟨s, hs, hsr⟩ := h r hr
    exact ⟨s, hs, hsr.trans hrw⟩

theorem exact_submenu_iff {P : Type*} {full seen : Set (Set P)} (h : seen ⊆ full) :
    (∀ w, leaks full w ↔ leaks seen w) ↔ ∀ r ∈ full, ∃ s ∈ seen, s ⊆ r := by
  constructor
  · exact fun e => (route_implication_iff full seen).mp (fun w => (e w).mp)
  · intro e w
    refine ⟨(route_implication_iff full seen).mpr e w, ?_⟩
    rintro ⟨s, hs, hsw⟩
    exact ⟨s, h hs, hsw⟩

theorem relative_detection_iff {P : Type*} (full seen adm : Set (Set P)) :
    (∀ w ∈ adm, leaks full w → leaks seen w) ↔
      ∀ r ∈ full, ∀ w ∈ adm, r ⊆ w → ∃ s ∈ seen, s ⊆ w := by
  constructor
  · exact fun h r hr w hw hrw => h w hw ⟨r, hr, hrw⟩
  · rintro h w hw ⟨r, hr, hrw⟩
    exact h r hr w hw hrw

theorem correlated_routes :
    let full : Set (Set Bool) := {{false}, {true}}
    let seen : Set (Set Bool) := {{false}}
    let adm : Set (Set Bool) := {w | false ∈ w ↔ true ∈ w}
    (∀ w ∈ adm, leaks full w ↔ leaks seen w) ∧
       ¬ (∀ w, leaks full w ↔ leaks seen w) := by
  dsimp only
  constructor
  · intro w h
    change (false ∈ w ↔ true ∈ w) at h
    simp [leaks, h]
  · intro e
    have h := e ({true} : Set Bool)
    simp [leaks] at h

def routeSets (org : Org) : Set (Set Part) :=
  {s | ∃ r ∈ org, s = {p | p ∈ r}}

def passing (x : Inside) : Set Part := {p | passes p x = true}

theorem route_reading (org : Org) (x : Inside) :
    isolates org x = false ↔ leaks (routeSets org) (passing x) := by
  classical
  simp [isolates, leaks, routeSets, passing, Set.subset_def]

theorem charged_realizes (w : Set Part) : ∃ x : Inside, x.sewer = .charged ∧ passing x = w := by
  classical
  refine ⟨xs (if Part.trap ∈ w then 0 else 1) (if Part.check ∈ w then .stuck else .closes)
    (if Part.cleanout ∈ w then .loose else .seated) (if Part.vent ∈ w then .clear else .blocked)
    .charged, rfl, ?_⟩
  ext p
  cases p <;> simp [passing, passes, xs]

theorem charged_coverage_iff (full seen : Org) :
    (∀ x : Inside, x.sewer = .charged → isolates full x = false → isolates seen x = false) ↔
      ∀ r ∈ routeSets full, ∃ s ∈ routeSets seen, s ⊆ r := by
  rw [← route_implication_iff]
  constructor
  · intro h w hw
    obtain ⟨x, hc, hx⟩ := charged_realizes w
    rw [← hx] at hw ⊢
    exact (route_reading seen x).mp (h x hc ((route_reading full x).mpr hw))
  · intro h x hc hx
    exact (route_reading seen x).mpr (h (passing x) ((route_reading full x).mp hx))

theorem silent_charge_obstructs (org : Org) (x : Inside) (hc : x.sewer = .charged)
    (hi : isolates org x = true) {I : Type} (S : PreSurgery (Γ org) Inside Drain.Outside I)
    (hs : S.ins = Prod.fst) (ho : S.out = Prod.snd) : ¬ Amalg S :=
  Surgery.DifunctionalComponents.not_amalg_of_corner (x := xs 0 .stuck .loose .clear .quiet) (x' := x)
    (y := ⟨false, false⟩) (y' := ⟨true, false⟩) (by simp [Γ, lawful, gasAtFixture, xs])
    (by simp [Γ, lawful, gasAtFixture, hc, hi]) (by simp [Γ, lawful, gasAtFixture, hc, hi])
    (by simp [Γ, lawful, xs]) S hs ho

section ActOutside
variable {X Y T O : Type}

/-- An exterior record `y` holds an act and a reading.  The reading is the value `g x` of the inside, and `P` says which
acts the inside permits. -/
def acts (g : X → O) (P : X → T → Prop) (act : Y → T) (read : Y → O) : Set (X × Y) :=
  {m | read m.2 = g m.1 ∧ P m.1 (act m.2)}

theorem exists_exterior_iff (g : X → O) (P : X → T → Prop) (act : Y → T) (read : Y → O) :
    (∃ (I : Type) (S : PreSurgery (acts g P act read) X Y I), S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔
      ∀ x x' y y', read y = g x → read y = g x' → read y' = g x → P x (act y) → P x' (act y) → P x' (act y') →
        P x (act y') := by
  have key : (fun (x : X) (y : Y) => ∃ m ∈ acts g P act read, m.1 = x ∧ m.2 = y) =
      fun x y => read y = g x ∧ P x (act y) := by
    funext x y; exact propext ⟨fun ⟨_, h, a, b⟩ => a ▸ b ▸ h, fun h => ⟨(x, y), h, rfl, rfl⟩⟩
  rw [Surgery.DifunctionalComponents.exists_amalg_iff_difunctional, key]
  constructor
  · exact fun h x x' y y' a a' b p p' q => (h x x' y y' ⟨a, p⟩ ⟨a', p'⟩ ⟨b.trans (a.symm.trans a'), q⟩).2
  · rintro h x x' y y' ⟨a, p⟩ ⟨a', p'⟩ ⟨b, q⟩
    have b' := b.trans (a'.symm.trans a)
    exact ⟨b', h x x' y y' a a' b' p p' q⟩

/-- The records with the one act `t`, with the reading as interface. -/
def actCut (g : X → O) (P : X → T → Prop) (act : Y → T) (read : Y → O) (t : T) :
    PreSurgery {m ∈ acts g P act read | act m.2 = t} X Y O where
  ins := Prod.fst
  out := Prod.snd
  ι := g
  κ := read
  compat _ hm := hm.1.1.symm

theorem amalg_actCut (g : X → O) (P : X → T → Prop) (act : Y → T) (read : Y → O) (t : T) :
    Amalg (actCut g P act read t) := by
  rintro ⟨x, y⟩ ⟨⟨_, p⟩, h⟩ ⟨x', y'⟩ ⟨_, h'⟩ e
  exact ⟨(x, y'), ⟨⟨Eq.symm e, (h.trans h'.symm : act y = act y') ▸ p⟩, h'⟩, rfl, rfl⟩

end ActOutside

theorem Γ_eq_acts (org : Org) :
    Γ org = acts (gasAtFixture org) (fun x t => t = true → x.sewer = .charged) Drain.Outside.test
      Drain.Outside.odor := by
  ext ⟨x, y⟩; cases h : y.test <;> simp [Γ, lawful, acts, h]

/-- The cut with the act on the exterior side and the gas value as interface.  If every charged inside leaks, that value
is the charged bit. -/
def exteriorCut (org : Org) : PreSurgery (Γ org) Inside Drain.Outside Bool where
  ins := Prod.fst
  out := Prod.snd
  ι := gasAtFixture org
  κ := Drain.Outside.odor
  compat m hm := by
    change lawful org m = true at hm
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm
    exact hm.1.symm

theorem exterior_amalg_iff (org : Org) :
    Amalg (exteriorCut org) ↔ ∀ x : Inside, x.sewer = .charged → isolates org x = «false» := by
  constructor
  · intro h x hc
    cases hx : isolates org x with
    | false => rfl
    | true => exact False.elim ((silent_charge_obstructs org x hc hx (exteriorCut org) rfl rfl) h)
  · intro h
    have gas (x : Inside) : gasAtFixture org x = (x.sewer == .charged) := by
      cases hc : x.sewer with
      | quiet => simp [gasAtFixture, hc]
      | charged => simp [gasAtFixture, hc, h x hc]
    rintro ⟨x,u⟩ hu ⟨y,t⟩ ht eqv
    change gasAtFixture org x = t.odor at eqv
    refine ⟨(x,t), ?_, rfl, rfl⟩
    change lawful org (y,t) = true at ht
    change lawful org (x,t) = true
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at ht ⊢
    rw [← gas x, eqv, ht.1, gas y]
    exact ⟨rfl, ht.2⟩

theorem some_exterior_interface_iff (org : Org) :
    (∃ (I : Type) (S : PreSurgery (Γ org) Inside Drain.Outside I),
      S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔
      ∀ x : Inside, x.sewer = .charged → isolates org x = «false» := by
  rw [Γ_eq_acts, exists_exterior_iff]
  constructor
  · intro h x hc
    by_contra hi
    have := h { x with sewer := .quiet } x ⟨false, false⟩ ⟨true, false⟩
    simp_all [gasAtFixture]
  · intro h x x' y y' a a' b p p' q t
    have := q t
    cases hs : x.sewer with
    | charged => rfl
    | quiet => simp_all [gasAtFixture]

theorem outside_interface_iff_empty_route (org : Org) :
    (∃ (I : Type) (S : PreSurgery (Γ org) Inside Drain.Outside I),
      S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔ [] ∈ org := by
  rw [some_exterior_interface_iff]
  constructor
  · intro h
    obtain ⟨x,hc,hx⟩ := charged_realizes ∅
    obtain ⟨s, ⟨r,hr,he⟩, hs⟩ := (route_reading org x).mp (h x hc)
    rw [hx, he] at hs
    cases r with
    | nil => exact hr
    | cons p r => exact False.elim (hs (by simp : p ∈ {z | z ∈ p :: r}))
  · intro hempty x _
    apply (route_reading org x).mpr
    exact ⟨∅, ⟨[],hempty,by ext; simp⟩, Set.empty_subset _⟩

theorem whole_not_unary_or :
    ¬ ∃ (a : Drain.Depth → Bool) (b : Check → Bool) (c : Drain.Plug → Bool) (d : Drain.Vent → Bool)
        (e : Drain.Sewer → Bool), ∀ x : Inside,
        isolates orgOut x = (a x.depth || b x.check || c x.plug || d x.vent || e x.sewer) := by
  rintro ⟨a,b,c,d,e,h⟩
  have off₁ := h (xs 0 .stuck .seated .clear .quiet)
  have off₂ := h (xs 2 .stuck .loose .clear .quiet)
  have on₃ := h (xs 2 .stuck .seated .clear .quiet)
  change false = (a 0 || b .stuck || c .seated || d .clear || e .quiet) at off₁
  change false = (a 2 || b .stuck || c .loose || d .clear || e .quiet) at off₂
  change true = (a 2 || b .stuck || c .seated || d .clear || e .quiet) at on₃
  revert off₁ off₂ on₃
  generalize a 0 = a₀
  generalize a 2 = a₂
  generalize b .stuck = bs
  generalize c .seated = cs
  generalize c .loose = cl
  generalize d .clear = dc
  generalize e .quiet = eqt
  decide +revert

theorem later_answer_iff (x : Inside) (b : Bool) :
    (∃ d : Drain.Depth, d.val ≤ x.depth.val ∧ x.depth.val ≤ d.val + 1 ∧
        isolates orgOut {x with depth := d} = b) ↔
    (if b then (x.plug = .seated ∧ (x.check = .closes ∨ 1 ≤ x.depth.val))
          else (x.plug = .loose ∨ (x.check = .stuck ∧ x.depth.val ≤ 1))) := by
  revert x b
  decide

end Cascade.Inspection.HiddenConditions.RouteCriterion
