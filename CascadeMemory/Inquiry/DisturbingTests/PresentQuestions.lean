import CascadeMemory.Inquiry.DisturbingTests.PointwiseCourses
import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests
import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import Organization.Incidence

/-!
# What the state is now, and what it was

Tests change the state they read, so a strategy can be asked what the state is once it has ended, or what it was at
the start.  Choosing tests by earlier readings can settle either question where no fixed list does.  Both cases are
governed by one remark (`exists_list_of_never_lost`): on a finite family, if whatever has been done each member can
still be settled, then one list settles all.

* The present (`settlesPresent_tfae`).  On a finite family that the tests do not leave, for an issue that the tests
  preserve, a list for each state, one strategy and one fixed list are equally able to settle the issue for the state
  at the end.  Finiteness (`IndexThenTest`), staying in the family (`Spent`) and preservation (`Covered`) are each
  needed.  Of finiteness, all that is used is that the states of the family differ in finitely many ways under lists
  of tests (`settlesPresent_tfae_of_finite_records`).  One list needs at most as many tests as the family has states
  times what the strategies need on a single state (`exists_settlesPresent_length_le`).
* What lasts (`exists_lasting_iff`).  On such a family, settling a downward-closed issue for the present and every
  later state never requires choice.  When states are grouped into wholes that may overlap, the tests preserve "all in
  one whole" exactly when they carry each whole into some whole (`preserved_mentionSome_iff`).  For the classes of a
  function, a nonempty set is settled lastingly when its states are future-equivalent (`EntryLedger.Fut`) in pairs
  (`mem_lasting_partIssue_iff`), and whether a list can settle this is decided by pairs of states, with a bound on the
  length (`exists_lasting_partIssue_iff_pairs`, `exists_lasting_partIssue_length_le`).
* The original (`exists_lost_of_not_fixed`).  If each state has its strategy and no fixed list settles, some tests,
  once done, put the answer for some state beyond every continuation.  When every test can be undone, some fixed list
  tells apart all that any strategy does (`exists_greatest_of_undo`).

A question about the original is one about the present of a state that carries its original along
(`carried_settlesPresent_iff`); the tests always preserve it (`preserved_carried`), but leave the family on which
original and present agree.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

open _root_.Inquiry.Resolution (Issue partIssue mentionSome)
open Withdrawal.Ledgers.EntryLedger (Fut)

theorem exists_list_of_never_lost {A E : Type*} {good : List E → A → Prop}
    (mono : ∀ w v a, good w a → good (w ++ v) a) {n : ℕ∞} {S : Set A} (hS : S.Finite)
    (h : ∀ w, ∀ a ∈ S, ∃ v : List E, (v.length : ℕ∞) ≤ n ∧ good (w ++ v) a) :
    ∃ w : List E, (w.length : ℕ∞) ≤ S.encard * n ∧ ∀ a ∈ S, good w a := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert a S ha hS ih =>
    obtain ⟨w, hl, hw⟩ := ih fun w b hb => h w b (.inr hb)
    obtain ⟨v, hv, hg⟩ := h w a (.inl rfl)
    refine ⟨w ++ v, ?_, ?_⟩
    · rw [Set.encard_insert_of_notMem ha, add_mul, one_mul, List.length_append, Nat.cast_add]
      exact add_le_add hl hv
    · rintro b (rfl | hb)
      exacts [hg, mono _ _ _ (hw b hb)]

variable {X E Y : Type}

/-- Every test takes a state of information that resolves `I` to one that does. -/
def Preserved (eff : E → X → X) (I : Issue X) : Prop := ∀ e, ∀ S ∈ I, eff e '' S ∈ I

/-- The sets on which `I` is resolved now and after any further tests. -/
def lasting (eff : E → X → X) (I : Issue X) : Issue X := {S | ∀ w, after eff w '' S ∈ I}

section lasting
variable {eff : E → X → X} {I : Issue X}

private theorem image_after_nil (S : Set X) : after eff [] '' S = S := Set.image_id S

theorem Preserved.after (h : Preserved eff I) (w : List E) : ∀ S ∈ I, after eff w '' S ∈ I := by
  induction w with
  | nil => intro S hS; rwa [image_after_nil]
  | cons e w ih =>
    intro S hS
    have := ih _ (h e S hS)
    rwa [Set.image_image] at this

theorem lasting_subset : lasting eff I ⊆ I := fun S hS => image_after_nil (eff := eff) S ▸ hS []

theorem preserved_lasting : Preserved eff (lasting eff I) := fun e S hS w => by
  have := hS (e :: w)
  rwa [Set.image_image]

theorem lasting_down (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (s t : Set X) (h : t ⊆ s)
    (hs : s ∈ lasting eff I) : t ∈ lasting eff I := fun w => hI _ _ (Set.image_mono h) (hs w)

theorem lasting_eq_self_iff : lasting eff I = I ↔ Preserved eff I :=
  ⟨fun h => h ▸ preserved_lasting, fun h => lasting_subset.antisymm fun S hS w => h.after w S hS⟩

theorem lasting_partIssue {A : Type} (f : X → A) :
    lasting eff (partIssue f) = partIssue fun x w => f (after eff w x) := by
  ext S
  simp only [lasting, partIssue, Set.mem_ofPred_eq, Set.forall_mem_image]
  exact ⟨fun h => ⟨fun w => (h w).choose, fun x hx => funext fun w => (h w).choose_spec hx⟩,
    fun ⟨a, ha⟩ w => ⟨a w, fun x hx => congrFun (ha x hx) w⟩⟩

theorem fut_iff_after {A : Type} {f : X → A} {x y : X} :
    Fut (fun z e => eff e z) f Set.univ x y ↔ ∀ u, f (after eff u x) = f (after eff u y) :=
  ⟨fun h u => h u fun _ _ => trivial, fun h u _ => h u⟩

theorem mem_lasting_partIssue_iff {A : Type} {f : X → A} {S : Set X} (hS : S.Nonempty) :
    S ∈ lasting eff (partIssue f) ↔ ∀ x ∈ S, ∀ y ∈ S, Fut (fun z e => eff e z) f Set.univ x y := by
  simp only [lasting_partIssue, fut_iff_after]
  constructor
  · rintro ⟨a, ha⟩ x hx y hy u
    exact congrFun ((ha x hx).trans (ha y hy).symm) u
  · obtain ⟨y, hy⟩ := hS
    exact fun h => ⟨fun u => f (after eff u y), fun x hx => funext (h x hx y hy)⟩

theorem preserved_mentionSome_iff {G : Type} (R : X → G → Prop) :
    Preserved eff (mentionSome R) ↔
      ∀ e g, (Organization.Incidence.up R (eff e '' Organization.Incidence.fib R g)).Nonempty := by
  constructor
  · intro h e g
    obtain ⟨g', hg'⟩ := h e (Organization.Incidence.fib R g) ⟨g, fun _ hx => hx⟩
    exact ⟨g', hg'⟩
  · rintro h e S ⟨g, hg⟩
    obtain ⟨g', hg'⟩ := h e g
    exact ⟨g', fun z hz => hg' (Set.image_mono (fun x hx => hg x hx) hz)⟩

end lasting

namespace Model
variable (M : Model X E Y)

theorem asks_preset (w : List E) (x : X) : M.asks (preset w) x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simp [preset, asks, ih]

theorem asks_eq_of_run_eq {t : Tree E Y} {x x' : X} (h : M.run t x = M.run t x') : M.asks t x = M.asks t x' :=
  List.ext_getElem? fun i => by rw [asks_getElem?, asks_getElem?, h]

theorem run_eq_of_run_asks {t : Tree E Y} {x x' : X}
    (h : M.run (preset (M.asks t x)) x' = M.run (preset (M.asks t x)) x) : M.run t x' = M.run t x := by
  induction t generalizing x x' with
  | done => rfl
  | ask e k ih =>
    simp only [asks, preset, run, List.cons.injEq] at h
    simp only [run, h.1, List.cons.injEq, true_and]
    exact ih _ h.2

theorem run_append_eq_iff {w v : List E} {x x' : X} :
    M.run (preset (w ++ v)) x = M.run (preset (w ++ v)) x' ↔ M.run (preset w) x = M.run (preset w) x' ∧
      M.run (preset v) (M.final w x) = M.run (preset v) (M.final w x') := by
  have hl (w : List E) (x : X) : (M.run (preset w) x).length = w.length := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => simp [preset, run, ih]
  rw [run_preset_append, run_preset_append]
  exact ⟨fun h => List.append_inj h (by rw [hl, hl]), fun h => by rw [h.1, h.2]⟩

/-- The states in which `t` can have ended, given that the state was in `F` at the start and that the readings are
those of `x`. -/
def presentCell (F : Set X) (t : Tree E Y) (x : X) : Set X :=
  (fun x' => M.final (M.asks t x') x') '' {x' | x' ∈ F ∧ M.run t x' = M.run t x}

/-- However the state in `F` was at the start, when `t` ends the readings resolve `I` for the state at the end. -/
def SettlesPresent (F : Set X) (I : Issue X) (t : Tree E Y) : Prop := ∀ x ∈ F, M.presentCell F t x ∈ I

variable {M} {F : Set X} {I : Issue X}

theorem settlesPresent_partIssue_iff {A : Type} {f : X → A} {t : Tree E Y} :
    M.SettlesPresent F (partIssue f) t ↔ ∀ x ∈ F, ∀ x' ∈ F, M.run t x = M.run t x' →
      f (M.final (M.asks t x) x) = f (M.final (M.asks t x') x') := by
  constructor
  · intro h x hx x' hx' hr
    obtain ⟨a, ha⟩ := h x hx
    exact (ha _ ⟨x, ⟨hx, rfl⟩, rfl⟩).trans (ha _ ⟨x', ⟨hx', hr.symm⟩, rfl⟩).symm
  · rintro h x hx
    refine ⟨f (M.final (M.asks t x) x), ?_⟩
    rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
    exact h x' hx' x hx hr

private theorem presentCell_asks_subset (t : Tree E Y) (x : X) :
    M.presentCell F (preset (M.asks t x)) x ⊆ M.presentCell F t x := by
  rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
  have hr' := M.run_eq_of_run_asks hr
  exact ⟨x', ⟨hx', hr'⟩, by simp only [asks_preset, M.asks_eq_of_run_eq hr']⟩

private theorem presentCell_append_subset_image (w v : List E) (x : X) :
    M.presentCell F (preset (w ++ v)) x ⊆ after M.effect v '' M.presentCell F (preset w) x := by
  rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
  refine ⟨_, ⟨x', ⟨hx', (M.run_append_eq_iff.1 hr).1⟩, rfl⟩, ?_⟩
  simp only [asks_preset, final_append]
  rfl

private theorem final_mem (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) (w : List E) : ∀ x ∈ F, M.final w x ∈ F := by
  induction w with
  | nil => exact fun _ h => h
  | cons e w ih => exact fun x hx => ih _ (hcl e x hx)

private theorem presentCell_append_subset (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) (w v : List E) (x : X) :
    M.presentCell F (preset (w ++ v)) x ⊆ M.presentCell F (preset v) (M.final w x) := by
  rintro _ ⟨x', ⟨hx', hr⟩, rfl⟩
  exact ⟨_, ⟨final_mem hcl w x' hx', (M.run_append_eq_iff.1 hr).2⟩, by simp only [asks_preset, final_append]⟩

theorem exists_settlesPresent_of_finite_records (hF : ((fun x (w : List E) => M.run (preset w) x) '' F).Finite)
    (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I)
    {n : ℕ∞} (h : ∀ x ∈ F, ∃ t : Tree E Y, ((M.asks t x).length : ℕ∞) ≤ n ∧ M.presentCell F t x ∈ I) :
    ∃ w : List E, (w.length : ℕ∞) ≤ ((fun x (w : List E) => M.run (preset w) x) '' F).encard * n ∧
      M.SettlesPresent F I (preset w) := by
  obtain ⟨w, hl, hw⟩ := exists_list_of_never_lost (n := n)
    (good := fun w (r : List E → List Y) => ∀ x ∈ F, (fun u => M.run (preset u) x) = r →
      M.presentCell F (preset w) x ∈ I)
    (fun w v r hr x hx he => hI _ _ (presentCell_append_subset_image w v x) (hp.after v _ (hr x hx he))) hF (by
      rintro w _ ⟨x, hx, rfl⟩
      obtain ⟨t, hn, ht⟩ := h _ (final_mem hcl w x hx)
      refine ⟨M.asks t (M.final w x), hn, fun y _ he => ?_⟩
      have he := congrFun he (w ++ M.asks t (M.final w x))
      have : M.presentCell F (preset (w ++ M.asks t (M.final w x))) y =
          M.presentCell F (preset (w ++ M.asks t (M.final w x))) x := by
        unfold presentCell
        rw [he]
      rw [this]
      exact hI _ _ ((presentCell_append_subset hcl w _ x).trans (presentCell_asks_subset t _)) ht)
  exact ⟨w, hl, fun x hx => hw _ ⟨x, hx, rfl⟩ x hx rfl⟩

theorem exists_settlesPresent_length_le (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I) {n : ℕ∞}
    (h : ∀ x ∈ F, ∃ t : Tree E Y, ((M.asks t x).length : ℕ∞) ≤ n ∧ M.presentCell F t x ∈ I) :
    ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * n ∧ M.SettlesPresent F I (preset w) := by
  obtain ⟨w, hl, hw⟩ := exists_settlesPresent_of_finite_records (hF.image _) hcl hI hp h
  exact ⟨w, hl.trans (by gcongr; exact Set.encard_image_le _ _), hw⟩

theorem settlesPresent_tfae_of_finite_records
    (hF : ((fun x (w : List E) => M.run (preset w) x) '' F).Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I) :
    [∀ x ∈ F, ∃ t, M.presentCell F t x ∈ I, ∃ t, M.SettlesPresent F I t,
      ∃ w : List E, M.SettlesPresent F I (preset w)].TFAE := by
  tfae_have 3 → 2 := fun ⟨w, hw⟩ => ⟨_, hw⟩
  tfae_have 2 → 1 := fun ⟨t, ht⟩ x hx => ⟨t, ht x hx⟩
  tfae_have 1 → 3 := fun h => by
    obtain ⟨w, -, hw⟩ := exists_settlesPresent_of_finite_records (n := ⊤) hF hcl hI hp fun x hx =>
      (h x hx).imp fun t ht => ⟨le_top, ht⟩
    exact ⟨w, hw⟩
  tfae_finish

theorem settlesPresent_tfae (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) (hp : Preserved M.effect I) :
    [∀ x ∈ F, ∃ t, M.presentCell F t x ∈ I, ∃ t, M.SettlesPresent F I t,
      ∃ w : List E, M.SettlesPresent F I (preset w)].TFAE :=
  settlesPresent_tfae_of_finite_records (hF.image _) hcl hI hp

theorem finite_records {Z : Type} {π : X → Z} (hπ : (π '' F).Finite)
    (h : ∀ x ∈ F, ∀ y ∈ F, π x = π y → ∀ w : List E, M.run (preset w) x = M.run (preset w) y) :
    ((fun x (w : List E) => M.run (preset w) x) '' F).Finite := by
  classical
  let g (z : Z) : List E → List Y :=
    if hz : ∃ x ∈ F, π x = z then fun w => M.run (preset w) hz.choose else fun _ => []
  refine (hπ.image g).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz : ∃ y ∈ F, π y = π x := ⟨x, hx, rfl⟩
  refine ⟨π x, ⟨x, hx, rfl⟩, ?_⟩
  simp only [g, dite_eq_left hz]
  exact funext fun w => h _ hz.choose_spec.1 _ hx hz.choose_spec.2 w

theorem settlesPresent_map_iff {X' A : Type} {M' : Model X' E Y} {j : X → X'}
    (hr : ∀ e x, M'.read e (j x) = M.read e x) (he : ∀ e x, M'.effect e (j x) = j (M.effect e x)) {g : X' → A}
    {t : Tree E Y} : M'.SettlesPresent (j '' F) (partIssue g) t ↔ M.SettlesPresent F (partIssue (g ∘ j)) t := by
  have h1 (x : X) : M'.run t (j x) = M.run t x ∧ M'.asks t (j x) = M.asks t x := by
    induction t generalizing x with
    | done => exact ⟨rfl, rfl⟩
    | ask e k ih => simp only [run, asks, hr, he, (ih _ _).1, (ih _ _).2, and_self]
  have h2 (w : List E) (x : X) : M'.final w (j x) = j (M.final w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => rw [final_cons, final_cons, he, ih]
  simp only [settlesPresent_partIssue_iff, Set.forall_mem_image, (h1 _).1, (h1 _).2, h2, Function.comp_apply]

theorem exists_lasting_iff (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hI : ∀ s t : Set X, t ⊆ s → s ∈ I → t ∈ I) :
    (∃ t, M.SettlesPresent F (lasting M.effect I) t) ↔
      ∃ w : List E, M.SettlesPresent F (lasting M.effect I) (preset w) := by
  have h := settlesPresent_tfae (M := M) (I := lasting M.effect I) hF hcl (lasting_down hI) preserved_lasting
  exact h _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))

/-- The list `v` tells the two states apart, or leaves them alike for `f` whatever is done later. -/
private def PairDone (M : Model X E Y) {A : Type} (f : X → A) (v : List E) (p : X × X) : Prop :=
  M.run (preset v) p.1 = M.run (preset v) p.2 → ∀ u, f (M.final (v ++ u) p.1) = f (M.final (v ++ u) p.2)

section pairs
variable {A : Type} {f : X → A}

private theorem pairDone_iff {v : List E} {x x' : X} : M.PairDone f v (x, x') ↔
    (M.run (preset v) x = M.run (preset v) x' →
      Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) := by
  simp only [PairDone, final_append, fut_iff_after]
  rfl

private theorem pairDone_append {w v : List E} {p : X × X} :
    M.PairDone f (w ++ v) p ↔
      (M.run (preset w) p.1 = M.run (preset w) p.2 → M.PairDone f v (M.final w p.1, M.final w p.2)) := by
  simp only [PairDone, run_append_eq_iff, and_imp, List.append_assoc, final_append]

private theorem PairDone.append {w : List E} {p : X × X} (h : M.PairDone f w p) (v : List E) :
    M.PairDone f (w ++ v) p := fun hr u => by
  simpa only [List.append_assoc] using h (M.run_append_eq_iff.1 hr).1 (v ++ u)

private theorem settles_iff_pairDone {w : List E} :
    M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) ↔ ∀ p ∈ F ×ˢ F, M.PairDone f w p := by
  rw [lasting_partIssue, settlesPresent_partIssue_iff]
  simp only [asks_preset, funext_iff, Prod.forall, Set.mem_prod, and_imp, PairDone, final_append]
  exact ⟨fun h x x' hx hx' => h x hx x' hx', fun h x hx x' hx' => h x x' hx hx'⟩

private theorem exists_short_pairDone (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) {p : X × X}
    (hp : p ∈ F ×ˢ F) (h : ∃ v, M.PairDone f v p) :
    ∃ v : List E, (v.length : ℕ∞) ≤ F.encard * F.encard ∧ M.PairDone f v p := by
  classical
  have h' : ∃ n, ∃ v : List E, v.length = n ∧ M.PairDone f v p := h.elim fun v hv => ⟨_, v, rfl, hv⟩
  obtain ⟨v, hv, hd⟩ := Nat.find_spec h'
  have hmin (u : List E) (hu : M.PairDone f u p) : v.length ≤ u.length := hv ▸ Nat.find_min' h' ⟨u, rfl, hu⟩
  refine ⟨v, ?_, hd⟩
  let g (i : Fin v.length) : X × X := (M.final (v.take i) p.1, M.final (v.take i) p.2)
  have open_ (i : Fin v.length) : M.run (preset (v.take i)) p.1 = M.run (preset (v.take i)) p.2 := by
    by_contra hn
    have := hmin (v.take i) fun hr => (hn hr).elim
    have := List.length_take_le (i : ℕ) v
    omega
  have key (i j : Fin v.length) (hij : i < j) : g i ≠ g j := by
    intro hg
    have hj : M.PairDone f (v.drop j) (g j) := pairDone_append.1 (by rwa [List.take_append_drop]) (open_ j)
    have := hmin (v.take i ++ v.drop j) (pairDone_append.2 fun _ =>
      show M.PairDone f (v.drop j) (g i) from hg ▸ hj)
    simp only [List.length_append, List.length_take, List.length_drop] at this
    have := j.2
    have : (i : ℕ) < j := hij
    omega
  have inj : Function.Injective g := fun i j hg => by
    rcases lt_trichotomy i j with h | h | h
    exacts [(key i j h hg).elim, h, (key j i h hg.symm).elim]
  have hr : Set.range g ⊆ F ×ˢ F := by
    rintro _ ⟨i, rfl⟩
    exact ⟨final_mem hcl _ _ hp.1, final_mem hcl _ _ hp.2⟩
  have hc := Set.encard_le_encard hr
  rw [← Set.image_univ, inj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
  rwa [Set.encard_prod] at hc

theorem exists_lasting_partIssue_length_le (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (h : ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
      Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x')) :
    ∃ w : List E, (w.length : ℕ∞) ≤ F.encard * F.encard * (F.encard * F.encard) ∧
      M.SettlesPresent F (lasting M.effect (partIssue f)) (preset w) := by
  obtain ⟨w, hl, hw⟩ := exists_list_of_never_lost (good := M.PairDone f) (fun _ v _ h => h.append v)
    (hF.prod hF) (n := F.encard * F.encard) fun w p hp => by
      have hq : (M.final w p.1, M.final w p.2) ∈ F ×ˢ F := ⟨final_mem hcl w _ hp.1, final_mem hcl w _ hp.2⟩
      obtain ⟨v, hv, hd⟩ := exists_short_pairDone hcl hq ((h _ hq.1 _ hq.2).imp fun _ => pairDone_iff.2)
      exact ⟨v, hv, pairDone_append.2 fun _ => hd⟩
  exact ⟨w, by rwa [Set.encard_prod] at hl, settles_iff_pairDone.2 hw⟩

theorem exists_lasting_partIssue_iff_pairs (hF : F.Finite) (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) :
    (∃ t, M.SettlesPresent F (lasting M.effect (partIssue f)) t) ↔
      ∀ x ∈ F, ∀ x' ∈ F, ∃ v, M.run (preset v) x = M.run (preset v) x' →
        Fut (fun z e => M.effect e z) f Set.univ (M.final v x) (M.final v x') := by
  rw [exists_lasting_iff hF hcl (RestrictionFutures.partIssue_down f)]
  exact ⟨fun ⟨w, hw⟩ x hx x' hx' => ⟨w, pairDone_iff.1 (settles_iff_pairDone.1 hw _ ⟨hx, hx'⟩)⟩,
    fun h => (exists_lasting_partIssue_length_le hF hcl h).imp fun _ h => h.2⟩

end pairs

/-! ### The original state -/

section original
variable {D : Pairs X}

theorem fixed_of_never_lost (hF : F.Finite) (hD : ∀ x x', D x x' → x ∈ F)
    (h : ∀ w, ∀ x ∈ F, ∃ v, ∀ x', D x x' → M.run (preset (w ++ v)) x ≠ M.run (preset (w ++ v)) x') : M.fixed D := by
  obtain ⟨w, -, hw⟩ := exists_list_of_never_lost (n := ⊤)
    (good := fun w x => ∀ x', D x x' → M.run (preset w) x ≠ M.run (preset w) x')
    (fun w v x hx x' hd hr => hx x' hd (M.run_append_eq_iff.1 hr).1) hF
    fun w x hx => (h w x hx).imp fun v hv => ⟨le_top, hv⟩
  exact ⟨w, fun x x' hd => hw x (hD x x' hd) x' hd⟩

theorem exists_lost_of_not_fixed (hF : F.Finite) (hD : ∀ x x', D x x' → x ∈ F) (hp : M.Pointwise D)
    (hn : ¬ M.fixed D) : ∃ w ≠ [], ∃ x ∈ F, ∀ v, ∃ x', D x x' ∧
      M.run (preset (w ++ v)) x = M.run (preset (w ++ v)) x' := by
  by_contra hc
  push Not at hc
  refine hn (fixed_of_never_lost hF hD fun w x hx => ?_)
  by_cases hw : w = []
  · obtain ⟨t, ht⟩ := hp x
    subst hw
    exact ⟨M.asks t x, fun x' hd hr => ht x' hd (M.run_eq_of_run_asks hr.symm).symm⟩
  · exact hc w hw x hx

theorem exists_greatest_of_undo (hF : F.Finite) (hu : ∀ e, ∃ u, ∀ x, M.final u (M.effect e x) = x) :
    ∃ w : List E, ∀ t, M.Refines (· ∈ F) (preset w) t := by
  have undo (w : List E) : ∃ u, ∀ x, M.final u (M.final w x) = x := by
    induction w with
    | nil => exact ⟨[], fun _ => rfl⟩
    | cons e w ih =>
      obtain ⟨u, hu'⟩ := ih
      obtain ⟨u', hu''⟩ := hu e
      exact ⟨u ++ u', fun x => by rw [final_cons, final_append, hu', hu'']⟩
  obtain ⟨w, -, hw⟩ := exists_list_of_never_lost (n := ⊤)
    (good := fun w (p : X × X) => ∀ t : Tree E Y, M.run (preset w) p.1 = M.run (preset w) p.2 →
      M.run t p.1 = M.run t p.2)
    (fun w v p h t hr => h t (M.run_append_eq_iff.1 hr).1) (hF.prod hF) fun w p _ => by
      by_cases h : ∃ t : Tree E Y, M.run t p.1 ≠ M.run t p.2
      · obtain ⟨t, ht⟩ := h
        obtain ⟨u, hu'⟩ := undo w
        refine ⟨u ++ M.asks t p.1, le_top, fun _ hr => (ht ?_).elim⟩
        have := (M.run_append_eq_iff.1 (M.run_append_eq_iff.1 hr).2).2
        rw [hu', hu'] at this
        exact (M.run_eq_of_run_asks this.symm).symm
      · push Not at h
        exact ⟨[], le_top, fun t _ => h t⟩
  exact ⟨w, fun t x x' hx hx' hr => hw (x, x') ⟨hx, hx'⟩ t hr⟩

theorem exists_greatest_of_injective [Finite X] (h : ∀ e, Function.Injective (M.effect e)) :
    ∃ w : List E, ∀ t, M.Refines (fun _ => True) (preset w) t := by
  obtain ⟨w, hw⟩ := exists_greatest_of_undo (M := M) Set.finite_univ fun e => by
    let σ : Equiv.Perm X := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (h e))
    refine ⟨List.replicate (orderOf σ - 1) e, fun x => ?_⟩
    have hk (k : ℕ) (x : X) : M.final (List.replicate k e) x = (σ ^ k) x := by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, final_cons, ih, pow_succ]; rfl
    rw [hk]
    change (σ ^ (orderOf σ - 1) * σ) x = x
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
    rfl
  exact ⟨w, fun t x x' _ _ => hw t x x' trivial trivial⟩

theorem fixed_iff_pointwise_of_injective [Finite X] (h : ∀ e, Function.Injective (M.effect e)) :
    M.fixed D ↔ M.Pointwise D := by
  refine ⟨fun ⟨w, hw⟩ x => ⟨preset w, hw x⟩, fun hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_greatest_of_injective h
  refine ⟨w, fun x x' hd hr => ?_⟩
  obtain ⟨t, ht⟩ := hp x
  exact ht x' hd (hw t x x' trivial trivial hr)

end original

/-- The same tests on a state that carries its original, in the first component, along unchanged. -/
def carried (M : Model X E Y) : Model (X × X) E Y where
  read e p := M.read e p.2
  effect e p := (p.1, M.effect e p.2)

theorem preserved_carried {Z : Type} (q : X → Z) : Preserved M.carried.effect (partIssue (q ∘ Prod.fst)) := by
  rintro e S ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ha p hp

theorem carried_settlesPresent_iff {Z : Type} (q : X → Z) (t : Tree E Y) :
    M.carried.SettlesPresent ((fun x => (x, x)) '' F) (partIssue (q ∘ Prod.fst)) t ↔
      separates (disagreements (· ∈ F) q) (M.run t) := by
  have hr (t : Tree E Y) (p : X × X) : M.carried.run t p = M.run t p.2 := by
    induction t generalizing p with
    | done => rfl
    | ask e k ih => simp only [run, ih]; rfl
  have hf (w : List E) (p : X × X) : (M.carried.final w p).1 = p.1 := by
    induction w generalizing p with
    | nil => rfl
    | cons e w ih => rw [final_cons, ih]; rfl
  rw [settlesPresent_partIssue_iff, separates_iff_resolves]
  simp only [Set.forall_mem_image, hr, hf, Function.comp_apply]
  exact ⟨fun h x x' hx hx' => h hx hx', fun h x hx x' hx' => h x x' hx hx'⟩

end Model

/-! ### Each condition is needed -/

namespace IndexThenTest

theorem present_adaptive_not_fixed :
    (∃ t, model.SettlesPresent Set.univ (partIssue Prod.snd) t) ∧
      ¬ ∃ w, model.SettlesPresent Set.univ (partIssue Prod.snd) (preset w) := by
  have hf (w : List (Option ℕ)) (x : ℕ × Bool) : model.final w x = x := by
    induction w with
    | nil => rfl
    | cons e w ih => exact ih
  have key (t : Tree (Option ℕ) ℕ) : model.SettlesPresent Set.univ (partIssue Prod.snd) t ↔
      separates (disagreements (fun _ => True) Prod.snd) (model.run t) := by
    rw [Model.settlesPresent_partIssue_iff, separates_iff_resolves]
    simp only [hf, Set.mem_univ, true_implies]
  simp only [key]
  exact ⟨⟨_, adaptive_not_fixed.1⟩, adaptive_not_fixed.2⟩

end IndexThenTest

namespace Spent

/-- A mode and a bit.  `none` reads the mode; `some i` reads the bit in mode `i` and in the other mode destroys the
mode, after which nothing is read. -/
def model : Model (Option Bool × Bool) (Option Bool) Bool where
  read
    | none, x => x.1.getD false
    | some i, x => if x.1 = some i then x.2 else false
  effect
    | none, x => x
    | some i, x => if x.1 = some i then x else (none, x.2)

/-- The states whose mode is intact; a test can leave this family. -/
def F : Set (Option Bool × Bool) := {x | x.1 ≠ none}

theorem adaptive_not_fixed :
    Preserved model.effect (partIssue id) ∧ (∃ t, model.SettlesPresent F (partIssue id) t) ∧
      ¬ ∃ w, model.SettlesPresent F (partIssue id) (preset w) := by
  refine ⟨?_, ⟨.ask none fun m => .ask (some m) fun _ => .done (), ?_⟩, ?_⟩
  · rintro e S ⟨a, ha⟩
    refine ⟨model.effect e a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg (model.effect e) (ha x hx)
  · rw [Model.settlesPresent_partIssue_iff]
    change ∀ x : Option Bool × Bool, x.1 ≠ none → ∀ x' : Option Bool × Bool, x'.1 ≠ none → _
    decide +kernel
  · rintro ⟨w, hw⟩
    rw [Model.settlesPresent_partIssue_iff] at hw
    simp only [Model.asks_preset, id] at hw
    have lost (w : List (Option Bool)) : model.run (preset w) (none, true) = model.run (preset w) (none, false) ∧
        ∀ b, model.final w (none, b) = (none, b) := by
      induction w with
      | nil => exact ⟨rfl, fun _ => rfl⟩
      | cons e w ih => cases e <;> simpa [Model.run, preset, Model.final_cons, model] using ih
    have key : ∃ m, model.run (preset w) (some m, true) = model.run (preset w) (some m, false) ∧
        model.final w (some m, true) ≠ model.final w (some m, false) := by
      clear hw
      induction w with
      | nil => exact ⟨true, rfl, by simp [Model.final_nil]⟩
      | cons e w ih =>
        cases e with
        | none => simpa [Model.run, preset, Model.final_cons, model] using ih
        | some i =>
          refine ⟨!i, ?_⟩
          have h := lost w
          cases i <;> simp_all [Model.run, preset, Model.final_cons, model]
    obtain ⟨m, hr, hne⟩ := key
    exact hne (hw _ (by simp [F]) _ (by simp [F]) hr)

end Spent

namespace Covered

/-- A mode, a bit and a cover.  `none` reads the mode; `some i` shows nothing, covers the bit in mode `i` and uncovers
it in the other. -/
def model : Model (Bool × Bool × Bool) (Option Bool) Bool where
  read
    | none, x => x.1
    | some _, _ => false
  effect
    | none, x => x
    | some i, x => (x.1, x.2.1, x.1 == i)

/-- What shows: the bit, or `false` when it is covered. -/
def shown (x : Bool × Bool × Bool) : Bool := if x.2.2 then false else x.2.1

theorem adaptive_not_fixed :
    (∃ t, model.SettlesPresent Set.univ (partIssue shown) t) ∧
      ¬ ∃ w, model.SettlesPresent Set.univ (partIssue shown) (preset w) := by
  refine ⟨⟨.ask none fun m => .ask (some m) fun _ => .done (), ?_⟩, ?_⟩
  · rw [Model.settlesPresent_partIssue_iff]
    simp only [Set.mem_univ, true_implies]
    decide +kernel
  · rintro ⟨w, hw⟩
    rw [Model.settlesPresent_partIssue_iff] at hw
    simp only [Model.asks_preset, Set.mem_univ, true_implies] at hw
    have hr (w : List (Option Bool)) (m k : Bool) :
        model.run (preset w) (m, true, k) = model.run (preset w) (m, false, k) := by
      induction w generalizing k with
      | nil => rfl
      | cons e w ih => cases e <;> exact congrArg (List.cons _) (ih _)
    have hk (w : List (Option Bool)) (m k : Bool) : ∃ k', ∀ b, model.final w (m, b, k) = (m, b, k') := by
      induction w generalizing k with
      | nil => exact ⟨k, fun _ => rfl⟩
      | cons e w ih =>
        cases e with
        | none => exact ih k
        | some i => exact ih (m == i)
    have key : ∃ m, ∀ b, model.final w (m, b, false) = (m, b, false) := by
      clear hw
      induction w using List.reverseRecOn with
      | nil => exact ⟨true, fun _ => rfl⟩
      | append_singleton w e ih =>
        cases e with
        | none =>
          obtain ⟨m, h⟩ := ih
          exact ⟨m, fun b => by rw [Model.final_append, h]; rfl⟩
        | some i =>
          obtain ⟨k', h⟩ := hk w (!i) false
          refine ⟨!i, fun b => ?_⟩
          rw [Model.final_append, h]
          cases i <;> rfl
    obtain ⟨m, hm⟩ := key
    have := hw (m, true, false) (m, false, false) (hr w m false)
    rw [hm, hm] at this
    simp [shown] at this

theorem not_preserved : ¬ Preserved model.effect (partIssue shown) := fun h => by
  have key := Model.settlesPresent_tfae (M := model) (F := Set.univ) Set.finite_univ (fun _ _ _ => trivial)
    (RestrictionFutures.partIssue_down shown) h
  exact adaptive_not_fixed.2
    ((key _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))).1 adaptive_not_fixed.1)

end Covered

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
