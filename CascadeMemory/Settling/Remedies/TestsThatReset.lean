import CascadeMemory.Settling.Remedies.ProtectedTests
import CascadeMemory.Dynamics.FutureEquivalence.IgnoredEdits
import CascadeMemory.Language.ConsequenceSystems.Exchange

/-!
# Settling with tests that reset elements under a protected condition

A case is an unknown set with the elements that ignore resets, and it never changes.  A test `(r, i)` brings about the
record `r` of resets (`IgnoredEdits.after`) and then takes the reading `i` of the set present.  With no element reset it
reads the set as found, and with all elements reset it is a complete reset.  The elements of `T` have been reset, so
that the tests whose records contain `T` remain.  A strategy is safe if at each of its records the condition `Q` holds
in every case then live.  `SettleableByResets R t Q T n Γ` says that a safe strategy settles `Γ` within `n` tests.  The
readings `t` and the condition `Q` are arbitrary.

What is settleable after more resets is settleable after fewer, and so is every part (`SettleableByResets.mono`).  For
every family and allowance, a part of a settleable family that is split by none of the remaining tests safe throughout
the part has a common acceptable response (`SettleableByResets.mem_mentionSome`).

**Two cases** that have acceptable responses but none in common are settleable within any allowance of at least one test
iff some remaining record satisfies `Q` in both and some reading there tells them apart (`pair_settleable_iff`).

**Known starts.**  Suppose that each element neither reset nor ignoring resets starts alike in all cases in which it
does not ignore them.  Then complete resets settle within an allowance whatever is settleable within it
(`settleable_iff_of_known`), and if there are at most `n + 1` cases and the type of responses is nonempty, the condition
on nonempty parts is sufficient within `n` tests (`settleable_iff_of_known_of_card`).  Without known starts neither
holds, even if every element answers resets and `Q` always holds: two cases can be told apart by resetting one of two
elements, though neither the set as found nor any complete reset tells them apart
(`Limits.CompleteResets.settled_by_one`), and the condition on parts can hold where no number of tests settles
(`Limits.CompleteResets.parts_not_sufficient`).

**Every single reset.**  Let `Q` be monotone and hold in a case at some record, and let a safe strategy be followed from
there.  Before each test, let single resets, additions before deletions, turn the set then present in that case into the
set at the record of the test.  They need not reset elements that are already as they should be.  Then `Q` holds in that
case after every single reset, through all the tests (`holds_throughout`).

**Consequences protected.**  Let each reading depend only on the consequences of the set present under a consequence
system.  At every remaining record at which `Q` holds in all cases of `Γ`, let the facts of the elements of `D` be
consequences in each of them, and let the cases of `Γ` agree apart from `D`.  Then no safe test separates two cases of `Γ` (`inseparable_of_agree_off`), and `Γ` is settleable within any given allowance iff one
response is acceptable throughout it (`settleable_iff_of_agree_off`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Dynamics.FutureEquivalence.IgnoredEdits
open Cascade.Withdrawal.Ledgers.EntryLedger (runOps runOps_append)

variable {E ι O Y : Type} {t : ι → Set E → O} {Q : Set E → Prop} {R : Set E × Set E → Y → Prop} {n : ℕ}
  {Γ Δ : Set (Set E × Set E)} {T T' A : Set E} {r x x' : Set E × Set E}

/-- The test `i` brings about the record `i.1` and then takes the reading `i.2`. -/
def readAfter (t : ι → Set E → O) (i : (Set E × Set E) × ι) (x : Set E × Set E) : O := t i.2 (after i.1 x)

/-- The tests that remain when the elements of `q.1` have been reset, and at whose record `Q` holds in every case of
`q.2`. -/
def allowed (ι : Type) (Q : Set E → Prop) (q : Set E × Set (Set E × Set E)) : Set ((Set E × Set E) × ι) :=
  {i | q.1 ⊆ i.1.1 ∧ ∀ x ∈ q.2, Q (after i.1 x)}

/-- When the elements of `T` have been reset, `Γ` is settleable within `n` further tests, at the record of each of which
`Q` holds in every case then live. -/
def SettleableByResets (R : Set E × Set E → Y → Prop) (t : ι → Set E → O) (Q : Set E → Prop) (T : Set E) (n : ℕ)
    (Γ : Set (Set E × Set E)) : Prop :=
  SettleableFrom R (readAfter t) (allowed ι Q) (fun q i o => (i.1.1, cell (readAfter t) q.2 i o)) (T, Γ) n Γ

theorem SettleableByResets.mono (hT : T ⊆ T') (hΔ : Δ ⊆ Γ) :
    SettleableByResets R t Q T' n Γ → SettleableByResets R t Q T n Δ :=
  fun ⟨σ, hw, hs⟩ => ⟨σ, Tree.WithinFrom.mono (Q := (Set E × Set (Set E × Set E))ᵒᵈ) (acc := allowed ι Q)
    (next := fun q i o => (i.1.1, cell (readAfter t) q.2 i o))
    (fun q q' (h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2) _ hi => ⟨h.1.trans hi.1, fun x hx => hi.2 x (h.2 hx)⟩)
    (fun i o q q' (h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2) =>
      show i.1.1 ⊆ i.1.1 ∧ cell (readAfter t) q'.2 i o ⊆ cell (readAfter t) q.2 i o from
        ⟨subset_rfl, fun _ hx => ⟨h.2 hx.1, hx.2⟩⟩)
    (show T ⊆ T' ∧ Δ ⊆ Γ from ⟨hT, hΔ⟩) hw, settles_mono R _ σ hΔ hs⟩

theorem SettleableByResets.mem_mentionSome (h : SettleableByResets R t Q T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (readAfter t) (allowed ι Q (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  obtain ⟨σ, hw, hσ⟩ := h
  induction σ generalizing T Γ n with
  | done y => exact ⟨y, fun z hz => hσ z (hΔ hz)⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hi : i ∈ allowed ι Q (T, Δ) := ⟨hw.1.1, fun z hz => hw.1.2 z (hΔ hz)⟩
      obtain ⟨o, ho⟩ : ∃ o, ∀ z ∈ Δ, readAfter t i z = o := by
        obtain rfl | ⟨x, hx⟩ := Δ.eq_empty_or_nonempty
        exacts [⟨t i.2 ∅, fun _ h => h.elim⟩, ⟨_, fun z hz => hs i hi z hz x hx⟩]
      exact ih o (Γ := cell (readAfter t) Γ i o) (fun z hz => ⟨hΔ hz, ho z hz⟩)
        (fun j hj => hs j ⟨hw.1.1.trans hj.1, hj.2⟩) (hw.2 _) (hσ _)

/-! ## Every single reset -/

theorem holds_throughout (hQ : Monotone Q) {w : Set E × Set E → Set E × Set E → List (Bool × E)}
    {σ : Tree ((Set E × Set E) × ι) O Y}
    (ho : (r :: (σ.path (fun x i => readAfter t i x) x).map Prod.fst).IsChain fun r r' =>
      ((w r r').Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
        runOps (editOutside x.2) (after r x) (w r r') = after r' x)
    (hw : σ.WithinFrom (allowed ι Q) (fun q i o => (i.1.1, cell (readAfter t) q.2 i o)) (T, Γ) n)
    (hx : x ∈ Γ) (h : Q (after r x)) (m : ℕ) :
    let l := (σ.path (fun x i => readAfter t i x) x).map Prod.fst
    Q (runOps (editOutside x.2) (after r x) ((List.zipWith w (r :: l) l).flatten.take m)) := by
  intro l
  induction σ generalizing T Γ n r m with
  | done y => simpa [l, Tree.path, runOps] using h
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hs := hw.1.2 x hx
      rw [Tree.path, List.map_cons, List.isChain_cons_cons] at ho
      obtain ⟨⟨hp, ho⟩, ho'⟩ := ho
      simp only [l, Tree.path, List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.take_append]
      rcases le_total m (w r i.1).length with hm | hm
      · rw [Nat.sub_eq_zero_of_le hm, List.take_zero, List.append_nil]
        exact holds_of_additions_first hp hQ h (ho ▸ hs) m
      · rw [List.take_of_length_le hm, runOps_append, ho]
        exact ih _ ho' (hw.2 _) ⟨hx, rfl⟩ hs _

/-! ## Two cases -/

theorem pair_settleable_iff (hx : ∃ y, R x y) (hx' : ∃ y, R x' y) (hR : {x, x'} ∉ mentionSome R) :
    SettleableByResets R t Q T (n + 1) {x, x'} ↔
      ∃ r i, T ⊆ r.1 ∧ Q (after r x) ∧ Q (after r x') ∧ t i (after r x) ≠ t i (after r x') := by
  constructor
  · intro h
    by_contra! hn
    refine hR (h.mem_mentionSome subset_rfl fun i hi => ?_)
    have e : readAfter t i x = readAfter t i x' := hn i.1 i.2 hi.1 (hi.2 x (.inl rfl)) (hi.2 x' (.inr rfl))
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [rfl, e, e.symm, rfl]
  · rintro ⟨r, i, hT, h1, h2, hne⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', hy'⟩ := hx'
    classical
    refine ⟨.ask (r, i) fun o => .done (if readAfter t (r, i) x = o then y else y'),
      ⟨⟨hT, by rintro _ (rfl | rfl); exacts [h1, h2]⟩, fun _ => trivial⟩, ?_⟩
    rintro o _ ⟨rfl | rfl, h⟩
    · simpa [h] using hy
    · have : readAfter t (r, i) x ≠ o := fun ho => hne (ho.trans h.symm)
      simpa [this] using hy'

/-! ## Known starts -/

theorem after_eq_of_known (hA : ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A)) (hr : T ⊆ r.1) :
    after r x = after (Set.univ, r.2 ∩ r.1 ∪ A \ r.1) x := by
  ext e
  have h1 := hA e
  have h2 := @hr e
  simp only [mem_after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and]
  tauto

theorem settleable_iff_of_known (hA : ∀ x ∈ Γ, ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A)) :
    SettleableByResets R t Q T n Γ ↔ SettleableByResets R t Q Set.univ n Γ := by
  refine ⟨?_, .mono (Set.subset_univ _) subset_rfl⟩
  rintro ⟨σ, hw, hs⟩
  induction σ generalizing T Γ n with
  | done y => exact ⟨.done y, trivial, hs⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have e (x) (hx : x ∈ Γ) := after_eq_of_known (hA x hx) hw.1.1
      obtain ⟨k', hk⟩ := (settlesFrom_ask_iff (R := R) (t := readAfter t) (Γ := Γ) (n := n)
        (next := fun q i o => (i.1.1, cell (readAfter t) q.2 i o))).2 ⟨(show
          ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2) ∈
        allowed ι Q (Set.univ, Γ) from ⟨subset_rfl, fun x hx => e x hx ▸ hw.1.2 x hx⟩), fun o => by
          have hc : cell (readAfter t) Γ ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2) o =
              cell (readAfter t) Γ i o := by
            ext x
            refine and_congr_right fun hx => ?_
            simp only [readAfter, e x hx]
          rw [hc]
          exact ih o (Γ := cell (readAfter t) Γ i o) (fun x hx f hf hfi => hA x hx.1 f hf fun h => hfi (hw.1.1 h))
            (hw.2 o) (hs o)⟩
      exact ⟨_, hk⟩

theorem settleable_iff_of_known_of_card [Nonempty Y] (hA : ∀ x ∈ Γ, ∀ e ∉ x.2, e ∉ T → (e ∈ x.1 ↔ e ∈ A))
    (hn : Γ.encard ≤ n + 1) :
    SettleableByResets R t Q T n Γ ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable (readAfter t) (allowed ι Q (T, Δ)) Δ → Δ ∈ mentionSome R := by
  refine ⟨fun h Δ hΔ _ hs => h.mem_mentionSome hΔ hs, fun h => ?_⟩
  obtain ⟨σ, hw, hs⟩ := (settleableFrom_cell_iff (t := readAfter t) (acc := fun K => allowed ι Q (Set.univ, K))
    (fun _ _ h _ hi => ⟨hi.1, fun x hx => hi.2 x (h hx)⟩) (.inl hn)).2 fun Δ hΔ hne hs => h Δ hΔ hne
      fun i hi x hx x' hx' => by
        have e (x) (hx : x ∈ Δ) := after_eq_of_known (hA x (hΔ hx)) hi.1
        have := hs ((Set.univ, i.1.2 ∩ i.1.1 ∪ A \ i.1.1), i.2)
          ⟨subset_rfl, fun x hx => e x hx ▸ hi.2 x hx⟩ x hx x' hx'
        simpa only [readAfter, e x hx, e x' hx'] using this
  refine SettleableByResets.mono (Set.subset_univ _) subset_rfl ⟨σ, ?_, hs⟩
  clear hs h hA hn
  induction σ generalizing Γ n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n => exact ⟨hw.1, fun o => by simpa only [Set.univ_subset_iff.1 hw.1.1] using ih o (hw.2 o)⟩

/-! ## Consequences protected -/

section AgreeOff

variable {F : Type*} {cl : Set F → Set F} (h : Language.ConsequenceSystems.IsConsequence cl) (f : E → F) {D : Set E}
  (ht : ∀ i A B, cl (f '' A) = cl (f '' B) → t i A = t i B)
  (hD : ∀ r, T ⊆ r.1 → (∀ x ∈ Γ, Q (after r x)) → ∀ x ∈ Γ, f '' D ⊆ cl (f '' after r x))
  (hΓ : ∀ r, T ⊆ r.1 → (∀ x ∈ Γ, Q (after r x)) → ∀ x ∈ Γ, ∀ x' ∈ Γ, after r x \ D = after r x' \ D)
include h ht hD hΓ

theorem inseparable_of_agree_off : Inseparable (readAfter t) (allowed ι Q (T, Γ)) Γ := by
  intro i hi
  have key (x) (hx : x ∈ Γ) (x') (hx' : x' ∈ Γ) : cl (f '' after i.1 x) ⊆ cl (f '' after i.1 x') := by
    rw [← h.idem (f '' after i.1 x')]
    refine h.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzD : z ∈ D
    · exact hD i.1 hi.1 hi.2 x' hx' ⟨z, hzD, rfl⟩
    · exact h.ext _ ⟨z, ((hΓ i.1 hi.1 hi.2 x hx x' hx').subset ⟨hz, hzD⟩).1, rfl⟩
  exact fun x hx x' hx' => ht _ _ _ ((key x hx x' hx').antisymm (key x' hx' x hx))

theorem settleable_iff_of_agree_off : SettleableByResets R t Q T n Γ ↔ Γ ∈ mentionSome R :=
  ⟨fun hs => hs.mem_mentionSome subset_rfl (inseparable_of_agree_off h f ht hD hΓ),
    fun ⟨y, hy⟩ => ⟨.done y, trivial, hy⟩⟩

end AgreeOff

/-! ## Complete resets are not enough, and unsplit parts do not suffice -/

namespace Limits.CompleteResets

/-- The one reading: whether anything is present. -/
def present (_ : Unit) (A : Set Bool) : Prop := A.Nonempty

theorem settled_by_one :
    let x : Set Bool × Set Bool := ({false}, ∅)
    let x' : Set Bool × Set Bool := ({true}, ∅)
    SettleableByResets (fun x (y : Prop) => y ↔ false ∈ x.1) present (fun _ => True) ∅ 1 {x, x'} ∧
      ∀ r, r.1 = ∅ ∨ r.1 = Set.univ → ∀ i, readAfter present (r, i) x = readAfter present (r, i) x' := by
  intro x x'
  have h1 : ¬ (after ({false}, ∅) x).Nonempty := by
    rintro ⟨e, he⟩
    cases e <;> simp [mem_after, x] at he
  have h1' : (after ({false}, ∅) x').Nonempty := ⟨true, by simp [mem_after, x']⟩
  refine ⟨⟨.ask (({false}, ∅), ()) fun o => .done ¬ o,
    ⟨⟨Set.empty_subset _, fun _ _ => trivial⟩, fun _ => trivial⟩, ?_⟩, ?_⟩
  · rintro o _ ⟨rfl | rfl, rfl⟩
    · exact iff_of_true h1 (by simp [x])
    · exact iff_of_false (not_not.2 h1') (by simp [x'])
  · rintro ⟨T, B⟩ (h | h) i <;> obtain rfl : T = _ := h
    · exact propext (iff_of_true ⟨false, by simp [mem_after, x]⟩ ⟨true, by simp [mem_after, x']⟩)
    · have : after (Set.univ, B) x = after (Set.univ, B) x' := by ext e; simp [mem_after, x, x']
      simp only [readAfter, this]

theorem parts_not_sufficient :
    let Γ : Set (Set Bool × Set Bool) := {(Set.univ, ∅), ({false}, ∅), ({true}, ∅)}
    (∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable (readAfter present) (allowed Unit (fun _ => True) (∅, Δ)) Δ →
      Δ ∈ mentionSome Eq) ∧ ∀ n, ¬ SettleableByResets Eq present (fun _ => True) ∅ n Γ := by
  intro Γ
  have one (j : Bool) (A : Set Bool) : (after ({j}, ∅) (A, ∅)).Nonempty ↔ (!j) ∈ A := by
    constructor
    · rintro ⟨e, he⟩
      cases e <;> cases j <;> simp_all [mem_after]
    · exact fun h => ⟨!j, by simp [mem_after, h]⟩
  constructor
  · rintro Δ hΔ ⟨z, hz⟩ hs
    refine ⟨z, fun x hx => ?_⟩
    have t (j : Bool) : (!j) ∈ x.1 ↔ (!j) ∈ z.1 := by
      have := hs (({j}, ∅), ()) ⟨Set.empty_subset _, fun _ _ => trivial⟩ x hx z hz
      obtain ⟨A, hA⟩ : ∃ A, x = (A, ∅) := by rcases hΔ hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, z = (B, ∅) := by rcases hΔ hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      subst hA hB
      simpa only [readAfter, present, one, eq_iff_iff] using this
    refine Prod.ext (Set.ext fun e => by simpa using t (!e)) ?_
    rcases hΔ hx with rfl | rfl | rfl <;> rcases hΔ hz with rfl | rfl | rfl <;> rfl
  · -- once the element `j` is reset, two cases that differ only in it are alike
    have lost {T : Set Bool} {n : ℕ} {Δ : Set (Set Bool × Set Bool)} (j : Bool) (hj : j ∈ T)
        (h : SettleableByResets Eq present (fun _ => True) T n Δ) (hx : (Set.univ, ∅) ∈ Δ) (hx' : ({!j}, ∅) ∈ Δ) :
        False := by
      obtain ⟨y, hy⟩ := h.mem_mentionSome (Δ := {(Set.univ, ∅), ({!j}, ∅)})
        (by rintro _ (rfl | rfl) <;> assumption) fun i hi => by
          have e : after i.1 (Set.univ, ∅) = after i.1 ({!j}, ∅) := by
            ext e
            have := hi.1 hj
            cases e <;> cases j <;> simp_all [mem_after]
          have e : readAfter present i (Set.univ, ∅) = readAfter present i ({!j}, ∅) := by simp only [readAfter, e]
          rintro _ (rfl | rfl) _ (rfl | rfl)
          exacts [rfl, e, e.symm, rfl]
      have : (Set.univ : Set Bool) = {!j} := congrArg Prod.fst ((hy _ (.inl rfl)).trans (hy _ (.inr rfl)).symm)
      have : j ∈ ({!j} : Set Bool) := this ▸ trivial
      simp at this
    rintro n ⟨σ, hw, hs⟩
    generalize (∅ : Set Bool) = T at hw
    induction σ generalizing T n with
    | done y =>
      have := congrArg Prod.fst ((hs _ (.inl rfl)).trans (hs _ (.inr (.inl rfl))).symm)
      have := (Set.ext_iff.1 this true).1 trivial
      simp at this
    | ask i k ih =>
      cases n with
      | zero => exact hw
      | succ n =>
        have sub (o : Prop) := (⟨k o, hw.2 o, hs o⟩ :
          SettleableByResets Eq present (fun _ => True) i.1.1 n (cell (readAfter present) Γ i o))
        have same (j : Bool) (hj : j ∈ i.1.1) :
            readAfter present i ({!j}, ∅) = readAfter present i (Set.univ, ∅) := by
          have : after i.1 ({!j}, ∅) = after i.1 (Set.univ, ∅) := by
            ext e
            cases e <;> cases j <;> simp_all [mem_after]
          simp only [readAfter, this]
        by_cases h0 : false ∈ i.1.1
        · exact lost false h0 (sub _) ⟨.inl rfl, rfl⟩ ⟨.inr (.inr rfl), same false h0⟩
        by_cases h1 : true ∈ i.1.1
        · exact lost true h1 (sub _) ⟨.inl rfl, rfl⟩ ⟨.inr (.inl rfl), same true h1⟩
        have hΓ : cell (readAfter present) Γ i True = Γ := by
          refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, eq_true ?_⟩
          rcases hx with rfl | rfl | rfl
          exacts [⟨true, by simp [mem_after, h1]⟩, ⟨false, by simp [mem_after, h0]⟩, ⟨true, by simp [mem_after, h1]⟩]
        have hw' := hw.2 True
        have hs' : settles Eq (readAfter present) _ (cell (readAfter present) Γ i True) := hs _
        rw [hΓ] at hs'
        exact ih _ _ hs' i.1.1 (by simpa only [hΓ] using hw')

end Limits.CompleteResets

end Cascade.Settling.Remedies
