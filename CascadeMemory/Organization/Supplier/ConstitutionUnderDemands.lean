import CascadeMemory.Dynamics.Breaking.Histories
import CascadeMemory.Organization.Supplier.LosingConstitution

/-!
# One unknown organization under a history of demands

An organization that only loses (`LosingConstitution`) loses under demands: its constitutive facts, pairs of a key and a
bearer, are the parts of one `Dynamics.Breaking` that nobody has described either, and the facts gone at each time are
what the demands up to it have broken (`DemandAccount`).  Findings are readings of constitution at times.

The courses that an organization can take have room in the sense of `Dynamics.Breaking.Histories.Room`, since there are
always further bearers that nobody read (`courses_room`).  So the demands matter only through their epochs, the steps
whose demand is not covered by that of the last epoch.

* Findings fit exactly when, moved to the epochs of their times, they fit an organization that only loses
  (`demandAccountable_iff`).  Five readings suffice under every schedule of demands (`demand_five`).  If no demand is
  covered by the one before it, moving the findings changes nothing (`Dynamics.Breaking.Histories.retime_rising`); under a
  repeated demand it does (`schedule_matters`).
* Findings settle that a fact is there at first and would survive the demand `e` alone exactly when, moved, they settle
  that it is there after some demand not below `e` (`demand_survives_iff`).  Findings made before the first demand never
  settle this (`demand_untested`).
* They settle the opposite exactly when, moved, they settle that the fact is absent at some time up to which no demand
  exceeds `e` (`demand_not_survives_iff`); if the next demand after `j₀` is the first not below `e`, that time is `j₀`
  (`demand_not_survives_iff_of_stop`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ConstitutionUnderDemands

open Cascade Cascade.Reference ChangingConstitution LosingConstitution
open Cascade.Dynamics (Breaking)
open Cascade.Dynamics.Breaking.Histories (past epoch epoch_mono epoch_epoch epoch_le epoch_live epoch_idle history_past
  retime lostBy Fit Under Fixes Room)

/-! ## 1. The courses of an organization -/

/-- The constitutive facts that hold at time `n`. -/
def present (A : ℕ → Atoms) (n : ℕ) : Set (Key × ℕ) := {p | Constitutive p.1 ∧ (A n).holds p.1 p.2}

/-- The courses of the facts of organizations that only lose. -/
def courses : Set (ℕ → Set (Key × ℕ)) := {F | ∃ D A, LossAccount D A ∧ F = present A}

variable {Dm : Type*} [Preorder Dm]

theorem holds_ofCells (C : ℕ → ℕ → Cell) (k : Key) (b : ℕ) : (ofCells C).holds k b ↔ (C k.whole b).holds k := by
  cases k <;> exact Iff.rfl

theorem courses_room (ds : ℕ → Dm) : Room courses ds := by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨D, A, hA, rfl⟩ s t hst p ⟨hk, hp⟩
    exact ⟨hk, hA.lost s t hst _ _ hk hp⟩
  rintro _ ⟨D, A', hA, rfl⟩ S hS
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ S, p.2 < B := by
    obtain ⟨M, hM⟩ := (hS.image Prod.snd).bddAbove
    exact ⟨M + 1, fun p hp => Nat.lt_succ_of_le (hM ⟨p, hp, rfl⟩)⟩
  let fuse : ℕ → ℕ → ℕ → Cell := fun m X b =>
    ⟨X = 0 ∧ m < b - B, False, fun c => X ∈ D ∧ X = 0 ∧ c = 0 ∧ m < b - B, fun _ => X = 0 ∧ m < b - B⟩
  let G : ℕ → Atoms := fun m => ofCells fun X b => if B ≤ b then fuse m X b else cellOf (A' m) X b
  have cell : ∀ m X b, cellOf (G m) X b = if B ≤ b then fuse m X b else cellOf (A' m) X b := fun _ _ _ => rfl
  have low : ∀ m k b, b < B → ((G m).holds k b ↔ (A' m).holds k b) := fun m k b hb => by
    rw [holds_ofCells, ite_eq_right (Nat.not_le.2 hb)]; cases k <;> exact Iff.rfl
  have high : ∀ m k b, B ≤ b → ((G m).holds k b ↔ (fuse m k.whole b).holds k) := fun m k b hb => by
    rw [holds_ofCells, ite_eq_left hb]
  have acc : LossAccount D fun n => G (epoch ds n) := by
    refine ⟨fun n X b => ?_, fun s t hst k b hk ht => ?_⟩
    · rw [cell]
      split_ifs with hb
      swap
      · exact hA.shaped _ X b
      refine ⟨Iff.rfl, fun _ a => a, False.elim, fun hd => ⟨id, ?_⟩, fun hd c hc => hd hc.1, fun i j k hi hj _ => ?_⟩
      · exact ⟨fun a => ⟨0, hd, a.1, rfl, a.2⟩, fun ⟨_, a⟩ => ⟨a.2.1, a.2.2.2⟩⟩
      · exact .inl (hi.2.2.1.trans hj.2.2.1.symm)
    · have ep := epoch_mono ds hst
      rcases lt_or_ge b B with hb | hb
      · exact (low _ _ _ hb).2 (hA.lost _ _ ep k b hk ((low _ _ _ hb).1 ht))
      have ht := (high _ _ _ hb).1 ht
      refine (high _ _ _ hb).2 ?_
      cases k with
      | constituent X => exact ⟨ht.1, lt_of_le_of_lt ep ht.2⟩
      | member X => exact ht
      | inComponent X c => exact ⟨ht.1, ht.2.1, ht.2.2.1, lt_of_le_of_lt ep ht.2.2.2⟩
      | reaches X ℓ => exact ⟨ht.1, lt_of_le_of_lt ep ht.2⟩
  refine ⟨_, ⟨D, _, acc, rfl⟩, fun n => ?_, fun n p hp => and_congr_right fun _ => low _ _ _ (hB p hp),
    fun j k hjk hsub => ?_⟩
  · show {p : Key × ℕ | _ ∧ (G (epoch ds n)).holds _ _} = {p | _ ∧ (G (epoch ds (epoch ds n))).holds _ _}
    rw [epoch_epoch]
  · set b := B + (epoch ds j + 1) with hb
    have h : ∀ n, (G (epoch ds n)).holds (.constituent 0) b ↔ epoch ds n < epoch ds j + 1 := fun n => by
      rw [high _ _ _ (by omega)]
      show (0 = 0 ∧ epoch ds n < b - B) ↔ _
      rw [show b - B = epoch ds j + 1 by omega]; simp
    have m : (Key.constituent 0, b) ∈ present (fun n => G (epoch ds n)) j := ⟨trivial, (h j).2 (by omega)⟩
    have := (h k).1 (hsub m).2
    have := epoch_mono ds hjk
    omega

theorem courses_stay : ∀ F ∈ courses, ∀ N, (fun t => F (min t N)) ∈ courses := by
  rintro _ ⟨D, A, hA, rfl⟩ N
  exact ⟨D, fun t => A (min t N), ⟨fun t => hA.shaped _, fun s t hst => hA.lost _ _ (min_le_min_right N hst)⟩, rfl⟩

theorem courses_ruin : ∀ F ∈ courses, (fun t => if t = 0 then F 0 else ∅) ∈ courses := by
  rintro _ ⟨D, A, hA, rfl⟩
  let none : Atoms := ofCells fun _ _ => ⟨False, False, fun _ => False, fun _ => False⟩
  have dead : ∀ k b, ¬ none.holds k b := fun k b => by cases k <;> exact id
  refine ⟨D, fun t => if t = 0 then A 0 else none, ⟨fun t => ?_, fun s t hst k b hk ht => ?_⟩, funext fun t => ?_⟩
  · split_ifs
    · exact hA.shaped 0
    · exact fun X b => ⟨Iff.rfl, fun _ => id, id, fun _ => ⟨id, ⟨False.elim, fun ⟨_, h⟩ => h⟩⟩, fun _ _ => id,
        fun _ _ _ h => h.elim⟩
  · by_cases h : t = 0
    · obtain rfl : s = 0 := by omega
      subst h; exact ht
    · simp only [ite_eq_right h] at ht; exact absurd ht (dead _ _)
  · by_cases h : t = 0
    · subst h; rfl
    · ext p
      simp only [present, ite_eq_right h]
      exact ⟨False.elim, fun a => dead _ _ a.2⟩

/-! ## 2. Findings about an organization under demands -/

/-- One organization, one `Breaking` of its constitutive facts, one history of demands. -/
structure DemandAccount (ds : ℕ → Dm) (D : Set ℕ) (A : ℕ → Atoms) (T : Breaking Dm (Key × ℕ)) : Prop where
  shaped : ∀ n, Shaped D (A n)
  within : ∀ n k b, Constitutive k → (A n).holds k b → (A 0).holds k b
  hist : ∀ n, T.history ∅ (past ds n) = lostBy (present A) n

def DemandAccountable (ds : ℕ → Dm) (r : List (Finding ℕ)) : Prop :=
  ∃ (D : Set ℕ) (A : ℕ → Atoms) (T : Breaking Dm (Key × ℕ)), DemandAccount ds D A T ∧ Meets A r

/-- The fact `p` is there at first, and the demand `e` alone would not break it. -/
def Survives (A : ℕ → Atoms) (T : Breaking Dm (Key × ℕ)) (e : Dm) (p : Key × ℕ) : Prop :=
  (A 0).holds p.1 p.2 ∧ p ∉ T.damage e ∅

variable {ds : ℕ → Dm} {D : Set ℕ} {A : ℕ → Atoms} {T : Breaking Dm (Key × ℕ)} {r : List (Finding ℕ)}

theorem DemandAccount.loss (h : DemandAccount ds D A T) : LossAccount D A := by
  refine ⟨h.shaped, fun s t hst k b hk ht => by_contra fun hs => ?_⟩
  have mono : Monotone fun n => T.history ∅ (past ds n) := monotone_nat_of_le_succ fun n => by
    rw [history_past]; exact T.subset_damage _ _
  have m : (k, b) ∈ lostBy (present A) s := ⟨⟨hk, h.within t k b hk ht⟩, fun a => hs a.2⟩
  rw [← h.hist s] at m
  have := mono hst m
  simp only at this
  rw [h.hist t] at this
  exact this.2 ⟨hk, ht⟩

theorem demandAccount_iff :
    DemandAccount ds D A T ↔ LossAccount D A ∧ ∀ n, T.history ∅ (past ds n) = lostBy (present A) n :=
  ⟨fun h => ⟨h.loss, h.hist⟩, fun ⟨h, hh⟩ => ⟨h.shaped, fun n => h.lost 0 n (Nat.zero_le _), hh⟩⟩

theorem meets_iff_fit (hr : ∀ e ∈ r, Constitutive e.2.1.1) : Meets A r ↔ Fit (present A) r :=
  forall₂_congr fun e he => iff_congr (and_iff_right (hr e he)).symm Iff.rfl

theorem constitutive_retime (hr : ∀ e ∈ r, Constitutive e.2.1.1) :
    ∀ e ∈ retime ds r, Constitutive e.2.1.1 := fun q hq => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq; exact hr e he

theorem forall_under_iff (hr : ∀ e ∈ r, Constitutive e.2.1.1) (Q : (ℕ → Set (Key × ℕ)) → Breaking Dm (Key × ℕ) → Prop) :
    (∀ F T, Under courses ds F T → Fit F r → Q F T) ↔
      ∀ D A T, DemandAccount ds D A T → Meets A r → Q (present A) T := by
  constructor
  · intro H D A T h hm
    exact H _ T ⟨⟨D, A, h.loss, rfl⟩, h.hist⟩ ((meets_iff_fit hr).1 hm)
  · rintro H _ T ⟨⟨D, A, hA, rfl⟩, hh⟩ hf
    exact H D A T (demandAccount_iff.2 ⟨hA, hh⟩) ((meets_iff_fit hr).2 hf)

theorem demandAccountable_iff_under (hr : ∀ e ∈ r, Constitutive e.2.1.1) :
    DemandAccountable ds r ↔ ∃ F T, Under courses ds F T ∧ Fit F r := by
  have := not_congr (forall_under_iff (ds := ds) hr fun _ _ => False)
  push Not at this
  simpa only [DemandAccountable, and_true] using this.symm

theorem fixes_iff_settles {t : ℕ} {p : Key × ℕ} {v : Bool} (hr : ∀ e ∈ r, Constitutive e.2.1.1) (hp : Constitutive p.1) :
    Fixes courses r t p v ↔ Settles r t p.1 p.2 v := by
  constructor
  · intro h D A hA hm
    exact (and_iff_right hp).symm.trans (h _ ⟨D, A, hA, rfl⟩ ((meets_iff_fit hr).1 hm))
  · rintro h _ ⟨D, A, hA, rfl⟩ hm
    exact (and_iff_right hp).trans (h D A hA ((meets_iff_fit hr).2 hm))

theorem survives_present {e : Dm} {p : Key × ℕ} (hp : Constitutive p.1) :
    (p ∈ present A 0 ∧ p ∉ T.damage e ∅) ↔ Survives A T e p := and_congr_left' (and_iff_right hp)

theorem demandAccountable_iff (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1) :
    DemandAccountable ds r ↔ LossAccountable (retime ds r) := by
  rw [demandAccountable_iff_under hr, Cascade.Dynamics.Breaking.Histories.fits_under_iff (courses_room ds)]
  constructor
  · rintro ⟨_, ⟨D, A, hA, rfl⟩, hm⟩
    exact ⟨D, A, hA, (meets_iff_fit (constitutive_retime hr)).2 hm⟩
  · rintro ⟨D, A, hA, hm⟩
    exact ⟨_, ⟨D, A, hA, rfl⟩, (meets_iff_fit (constitutive_retime hr)).1 hm⟩

theorem demand_five (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1)
    (h : ∀ r', r' ⊆ r → r'.length ≤ 5 → DemandAccountable ds r') : DemandAccountable ds r := by
  rw [demandAccountable_iff ds r hr, five_suffice]
  intro l hl hlen
  have src : ∀ l : List (Finding ℕ), l ⊆ retime ds r → ∃ r', r' ⊆ r ∧ r'.length = l.length ∧ retime ds r' = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], by simp, rfl, rfl⟩
    | cons q l ih =>
      intro hl
      obtain ⟨hq, hl⟩ := List.cons_subset.1 hl
      obtain ⟨r', a, b, c⟩ := ih hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact ⟨e :: r', List.cons_subset.2 ⟨he, a⟩, by simp [b], by simp [retime, ← c]⟩
  obtain ⟨r', a, b, rfl⟩ := src l hl
  exact (demandAccountable_iff ds r' fun e he => hr e (a he)).1 (h r' a (by omega))

theorem demand_survives_iff (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1)
    (hacc : DemandAccountable ds r) (e : Dm) (p : Key × ℕ) (hp : Constitutive p.1) :
    (∀ D A T, DemandAccount ds D A T → Meets A r → Survives A T e p) ↔
      ∃ j, 0 < j ∧ e ≤ ds j ∧ Settles (retime ds r) (epoch ds j) p.1 p.2 true := by
  simp only [← fixes_iff_settles (constitutive_retime hr) hp, ← survives_present hp]
  rw [← forall_under_iff hr fun F T => p ∈ F 0 ∧ p ∉ T.damage e ∅]
  exact Cascade.Dynamics.Breaking.Histories.survives_iff (courses_room ds) r ((demandAccountable_iff_under hr).1 hacc) e p

theorem demand_not_survives_iff_of_stop (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1)
    (e : Dm) (p : Key × ℕ) (hp : Constitutive p.1) (j₀ : ℕ) (run : ∀ i, 0 < i → i ≤ j₀ → ds i ≤ e)
    (stop : ¬ ds (j₀ + 1) ≤ e) :
    (∀ D A T, DemandAccount ds D A T → Meets A r → ¬ Survives A T e p) ↔
      Settles (retime ds r) (epoch ds j₀) p.1 p.2 false := by
  simp only [← fixes_iff_settles (constitutive_retime hr) hp, ← survives_present hp]
  rw [← forall_under_iff hr fun F T => ¬ (p ∈ F 0 ∧ p ∉ T.damage e ∅)]
  exact Cascade.Dynamics.Breaking.Histories.not_survives_iff_of_stop (courses_room ds) r e p j₀ run stop

theorem demand_not_survives_iff (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1) (e : Dm)
    (p : Key × ℕ) (hp : Constitutive p.1) :
    (∀ D A T, DemandAccount ds D A T → Meets A r → ¬ Survives A T e p) ↔
      ∃ j, (∀ i, 0 < i → i ≤ j → ds i ≤ e) ∧ Settles (retime ds r) (epoch ds j) p.1 p.2 false := by
  simp only [← fixes_iff_settles (constitutive_retime hr) hp, ← survives_present hp]
  rw [← forall_under_iff hr fun F T => ¬ (p ∈ F 0 ∧ p ∉ T.damage e ∅)]
  exact Cascade.Dynamics.Breaking.Histories.not_survives_iff (courses_room ds) courses_stay r e p

theorem demand_untested (ds : ℕ → Dm) (r : List (Finding ℕ)) (hr : ∀ e ∈ r, Constitutive e.2.1.1)
    (before : ∀ x ∈ r, x.1 = 0) (hacc : DemandAccountable ds r) (e : Dm) (p : Key × ℕ) (hp : Constitutive p.1) :
    ¬ ∀ D A T, DemandAccount ds D A T → Meets A r → Survives A T e p := by
  simp only [← survives_present hp]
  rw [← forall_under_iff hr fun F T => p ∈ F 0 ∧ p ∉ T.damage e ∅]
  exact Cascade.Dynamics.Breaking.Histories.nothing_untested (courses_room ds) courses_ruin r before
    ((demandAccountable_iff_under hr).1 hacc) e p

theorem schedule_matters :
    let r : List (Finding ℕ) := [(1, ((.constituent 0, 0), true)), (2, ((.constituent 0, 0), false))]
    DemandAccountable (fun n : ℕ => n) r ∧ ¬ DemandAccountable (fun _ : ℕ => (0 : ℕ)) r := by
  intro r
  have hr : ∀ e ∈ r, Constitutive e.2.1.1 := by simp [r, Constitutive]
  have e1 : ∀ ds : ℕ → ℕ, epoch ds 1 = 1 := fun ds => epoch_live fun h => h.1 rfl
  rw [demandAccountable_iff _ _ hr, demandAccountable_iff _ _ hr]
  constructor
  · have e2 : epoch (fun n : ℕ => n) 2 = 2 := epoch_live (n := 1) fun h => by
      have := h.2; rw [e1] at this; omega
    refine ⟨{0}, comps (fun t => if t ≤ 1 then {0} else ∅), loss_comps _ (fun s t hst => ?_) 0 0 (by simp), ?_⟩
    · split_ifs <;> first | exact subset_rfl | exact Set.empty_subset _ | omega
    · simp [retime, r, e1, e2, Meets, Says, comps, ofCells, Atoms.holds]
  · have e2 : epoch (fun _ : ℕ => (0 : ℕ)) 2 = 1 := by
      rw [epoch_idle (n := 1) (by rw [e1]; exact ⟨one_ne_zero, le_rfl⟩), e1]
    rintro ⟨D, A, _, hm⟩
    have a : (A 1).constituent 0 0 := (hm (1, ((.constituent 0, 0), true)) (by simp [retime, r, e1])).2 rfl
    exact Bool.false_ne_true ((hm (1, ((.constituent 0, 0), false)) (by simp [retime, r, e2])).1 a)

end Cascade.Organization.Supplier.ConstitutionUnderDemands
