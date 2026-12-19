import COMMISSIONS.«B3-A05».exterior.Redundant

/-! B3-A05 retrospective consequences, on the returned static route and charge laws.
The route criterion is extensional. A route is identified here by its set of
required passing members. It makes no claim about measured physical transport. -/

namespace B3A05.Recovery

open B3A05.Redundant Cascade.Assembly

/-- Some listed route is entirely passing. -/
def leaks {P : Type*} (routes : Set (Set P)) (passing : Set P) : Prop :=
  ∃ r ∈ routes, r ⊆ passing

/-- Every full-positive reading is detected exactly when every full route
contains a monitored route, if all passing sets are admissible. -/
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

/-- The exact criterion on an arbitrary admitted family: each full route
forces detection only in those admitted passing sets that contain it. -/
theorem relative_detection_iff {P : Type*} (full seen adm : Set (Set P)) :
    (∀ w ∈ adm, leaks full w → leaks seen w) ↔
      ∀ r ∈ full, ∀ w ∈ adm, r ⊆ w → ∃ s ∈ seen, s ⊆ w := by
  constructor
  · exact fun h r hr w hw hrw => h w hw ⟨r, hr, hrw⟩
  · rintro h w hw ⟨r, hr, hrw⟩
    exact h r hr w hw hrw

/-- Restricted admission can make incomparable routes observationally equivalent. -/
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

def routeSets (org : Redundant.Org) : Set (Set Redundant.Part) :=
  {s | ∃ r ∈ org, s = {p | p ∈ r}}

def passing (x : Redundant.Inside) : Set Redundant.Part := {p | Redundant.passes p x = true}

theorem route_reading (org : Redundant.Org) (x : Redundant.Inside) :
    Redundant.isolates org x = false ↔ leaks (routeSets org) (passing x) := by
  classical
  simp [Redundant.isolates, leaks, routeSets, passing, Set.subset_def]

/-- Abstract passing-set independence is realized by the returned four static member laws. -/
theorem charged_realizes (w : Set Redundant.Part) : ∃ x : Redundant.Inside, x.sewer = .charged ∧ passing x = w := by
  classical
  refine ⟨Redundant.xs (if Redundant.Part.trap ∈ w then 0 else 1) (if Redundant.Part.check ∈ w then .stuck else .closes)
    (if Redundant.Part.cleanout ∈ w then .loose else .seated) (if Redundant.Part.vent ∈ w then .clear else .blocked)
    .charged, rfl, ?_⟩
  ext p
  cases p <;> simp [passing, Redundant.passes, Redundant.xs]

theorem charged_coverage_iff (full seen : Redundant.Org) :
    (∀ x : Redundant.Inside, x.sewer = .charged → Redundant.isolates full x = false → Redundant.isolates seen x = false) ↔
      ∀ r ∈ routeSets full, ∃ s ∈ routeSets seen, s ⊆ r := by
  rw [← route_implication_iff]
  constructor
  · intro h w hw
    obtain ⟨x, hc, hx⟩ := charged_realizes w
    rw [← hx] at hw ⊢
    exact (route_reading seen x).mp (h x hc ((route_reading full x).mpr hw))
  · intro h x hc hx
    exact (route_reading seen x).mpr (h (passing x) ((route_reading full x).mp hx))

/-- With the act outside, a charged isolating state creates the three admitted corners
of the forbidden rectangle. A quiet context is available independently. -/
theorem silent_charge_obstructs (org : Redundant.Org) (x : Redundant.Inside) (hc : x.sewer = .charged)
    (hi : Redundant.isolates org x = true) {I : Type} (S : PreSurgery (Redundant.Γ org) Redundant.Inside Outside I)
    (hs : S.ins = Prod.fst) (ho : S.out = Prod.snd) : ¬ Amalg S := by
  let z := Redundant.xs 0 .stuck .loose .clear .quiet
  let u : Outside := ⟨false,false⟩
  let t : Outside := ⟨true,false⟩
  have a : (z,u) ∈ Redundant.Γ org := by simp [Redundant.Γ, Redundant.lawful, Redundant.gasAtFixture, z, Redundant.xs, u]
  have b : (x,u) ∈ Redundant.Γ org := by simp [Redundant.Γ, Redundant.lawful, Redundant.gasAtFixture, u, hc, hi]
  have c : (x,t) ∈ Redundant.Γ org := by simp [Redundant.Γ, Redundant.lawful, Redundant.gasAtFixture, t, hc, hi]
  have e1 := S.compat _ a
  have e2 := S.compat _ b
  have e3 := S.compat _ c
  rw [hs, ho] at e1 e2 e3
  intro amalg
  obtain ⟨m, hm, hm1, hm2⟩ := (amalg_iff S).1 amalg _ a _ c (by rw [hs,ho]; exact e1.trans (e2.symm.trans e3))
  rw [hs] at hm1
  rw [ho] at hm2
  have eqm : m = (z,t) := Prod.ext hm1 hm2
  rw [eqm] at hm
  simp [Redundant.Γ, Redundant.lawful, z, Redundant.xs, t] at hm

/-- If every charged inside leaks, the global gas value is the charged bit.
The ordinary exterior cut can then use that single bit as its interface. -/
def exteriorCut (org : Redundant.Org) : PreSurgery (Redundant.Γ org) Redundant.Inside Outside Bool where
  ins := Prod.fst
  out := Prod.snd
  ι := Redundant.gasAtFixture org
  κ := Outside.odor
  compat m hm := by
    change Redundant.lawful org m = true at hm
    simp only [Redundant.lawful, Bool.and_eq_true, beq_iff_eq] at hm
    exact hm.1.symm

theorem exterior_amalg_iff (org : Redundant.Org) :
    Amalg (exteriorCut org) ↔ ∀ x : Redundant.Inside, x.sewer = .charged → Redundant.isolates org x = false := by
  constructor
  · intro h x hc
    cases hx : Redundant.isolates org x with
    | false => rfl
    | true => exact False.elim ((silent_charge_obstructs org x hc hx (exteriorCut org) rfl rfl) h)
  · intro h
    have gas (x : Redundant.Inside) : Redundant.gasAtFixture org x = (x.sewer == .charged) := by
      cases hc : x.sewer with
      | quiet => simp [Redundant.gasAtFixture, hc]
      | charged => simp [Redundant.gasAtFixture, hc, h x hc]
    rw [amalg_iff]
    rintro ⟨x,u⟩ hu ⟨y,t⟩ ht eqv
    change Redundant.gasAtFixture org x = t.odor at eqv
    refine ⟨(x,t), ?_, rfl, rfl⟩
    change Redundant.lawful org (y,t) = true at ht
    change Redundant.lawful org (x,t) = true
    simp only [Redundant.lawful, Bool.and_eq_true, beq_iff_eq] at ht ⊢
    rw [← gas x, eqv, ht.1, gas y]
    exact ⟨rfl, ht.2⟩

theorem some_exterior_interface_iff (org : Redundant.Org) :
    (∃ (I : Type) (S : PreSurgery (Redundant.Γ org) Redundant.Inside Outside I),
      S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔
      ∀ x : Redundant.Inside, x.sewer = .charged → Redundant.isolates org x = false := by
  constructor
  · rintro ⟨I,S,hs,ho,ha⟩ x hc
    cases hx : Redundant.isolates org x with
    | false => rfl
    | true => exact False.elim ((silent_charge_obstructs org x hc hx S hs ho) ha)
  · exact fun h => ⟨Bool, exteriorCut org, rfl, rfl, (exterior_amalg_iff org).mpr h⟩

/-- Every member can be closed simultaneously. The exceptional route families
are precisely those with an empty, hence unconditionally traversable, route. -/
theorem outside_interface_iff_empty_route (org : Redundant.Org) :
    (∃ (I : Type) (S : PreSurgery (Redundant.Γ org) Redundant.Inside Outside I),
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

/-- Rectangularity of the complement fails too: the whole is neither a purely unary
disjunction nor a purely unary conjunction. The trap/valve block itself is an OR. -/
theorem whole_not_unary_or :
    ¬ ∃ (a : Depth → Bool) (b : Check → Bool) (c : Plug → Bool) (d : Vent → Bool)
        (e : Sewer → Bool), ∀ x : Redundant.Inside,
        Redundant.isolates Redundant.orgOut x = (a x.depth || b x.check || c x.plug || d x.vent || e x.sewer) := by
  rintro ⟨a,b,c,d,e,h⟩
  have off₁ := h (Redundant.xs 0 .stuck .seated .clear .quiet)
  have off₂ := h (Redundant.xs 2 .stuck .loose .clear .quiet)
  have on₃ := h (Redundant.xs 2 .stuck .seated .clear .quiet)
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

/-- Complete one-step possibility field for a specified current assembly under the
returned one-unit loss law. Possible success is current success; possible failure
tests the worst permitted loss. Outside evidence has already been fixed or discharged. -/
theorem later_answer_iff (x : Redundant.Inside) (b : Bool) :
    (∃ d : Depth, d.val ≤ x.depth.val ∧ x.depth.val ≤ d.val + 1 ∧
        Redundant.isolates Redundant.orgOut {x with depth := d} = b) ↔
    (if b then (x.plug = .seated ∧ (x.check = .closes ∨ 1 ≤ x.depth.val))
          else (x.plug = .loose ∨ (x.check = .stuck ∧ x.depth.val ≤ 1))) := by
  revert x b
  decide

end B3A05.Recovery
