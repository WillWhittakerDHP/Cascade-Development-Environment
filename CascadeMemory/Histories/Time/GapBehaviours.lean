import CascadeMemory.Histories.Time.SegmentedHistories
import Mathlib.Data.Set.Piecewise

/-!
# Histories as one behaviour for each gap of the log, and joint histories of coupled parts

The steps of a history on `[a, c]` with the log `l` leave `l.length + 1` closed gaps, some perhaps a single instant.  If
operations start at formed values, the history is one admissible behaviour on each gap, with the steps joining the end
of one gap to the start of the next (`Follows`): every history has such behaviours (`Hist.exists_follows`), and
behaviours that follow a log are those of a history (`Follows.exists_hist`).  Where the segments of a history are cut
plays no part.

Let the parts `i : ι`, at least one, have their own laws and take part in each operation in their own way, and let a
condition `C` bind their values at every instant (`SegmentLaw.pi`, `piStep`).
* Joint behaviours follow a log exactly when those of each part do and the values in each gap satisfy `C`
  (`follows_pi_iff`).
* So histories of the parts with one log, each cut into segments in its own way, come from a joint history exactly when
  their values at one instant after equally many steps satisfy `C` (`exists_joint_hist_iff`).
* If no group is empty, coupling the parts group by group, and then the groups, is coupling them all at once
  (`follows_sigma_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

universe u v w

section Defs
variable {T : Type u} {V : Type v} {O : Type w} [LE T]

/-- The behaviours `p 0, p 1, …` on the successive gaps of the log, from `a` to `c`.  Behaviours past the last gap are
not read. -/
def Follows (D : SegmentLaw T V) (Ev : O → V → V → Prop) (c : T) : T → List (T × O) → (ℕ → T → V) → Prop
  | a, [], p => a ≤ c ∧ D.L.Adm a c (p 0)
  | a, e :: l, p => a ≤ e.1 ∧ D.L.Adm a e.1 (p 0) ∧ Ev e.2 (p 0 e.1) (p 1 e.1) ∧ Follows D Ev c e.1 l fun n => p (n + 1)

/-- `t` lies in the gap after `n` steps, the ends included. -/
def InGap (c : T) : T → List (T × O) → ℕ → T → Prop
  | a, [], 0, t => a ≤ t ∧ t ≤ c
  | _, [], _ + 1, _ => False
  | a, e :: _, 0, t => a ≤ t ∧ t ≤ e.1
  | _, e :: l, n + 1, t => InGap c e.1 l n t

/-- The occurrences of the log, with the values that the behaviours have there. -/
def stepsOf : List (T × O) → (ℕ → T → V) → List (Step T O V)
  | [], _ => []
  | e :: l, p => ⟨e.1, e.2, p 0 e.1, p 1 e.1⟩ :: stepsOf l fun n => p (n + 1)

/-- The history has the value `v` at `t`, after its first `n` steps and before the others. -/
def Hist.VisitsAfter {D : SegmentLaw T V} {Ev : O → V → V → Prop} :
    {a c : T} → {x y : V} → Hist D Ev a c x y → ℕ → T → V → Prop
  | _, _, _, _, .done a x _, n, t, v => n = 0 ∧ t = a ∧ v = x
  | a, _, _, _, .seg (b := b) p _ _ _ rest, n, t, v => (n = 0 ∧ (a ≤ t ∧ t ≤ b) ∧ v = p t) ∨ rest.VisitsAfter n t v
  | a, _, x, _, .evt _ _ _, 0, t, v => t = a ∧ v = x
  | _, _, _, _, .evt _ _ rest, n + 1, t, v => rest.VisitsAfter n t v

end Defs

section One
variable {T : Type u} {V : Type v} {O : Type w}

theorem Hist.visits_iff_exists_after [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y v : V}
    (h : Hist D Ev a c x y) :
    h.Visits t v ↔ ∃ n, h.VisitsAfter n t v := by
  induction h with
  | done => simp [Visits, VisitsAfter]
  | seg _ _ _ _ _ ih => simp [Visits, VisitsAfter, ih, exists_or, and_assoc]
  | evt _ _ _ ih =>
    rw [← Nat.or_exists_add_one]
    simp only [Visits, VisitsAfter, ih]

section Preorder
variable [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

theorem Follows.formed {c : T} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V}, Follows D Ev c a l p →
    ∀ {n t}, InGap c a l n t → D.Φ (p n t)
  | _, [], _, h, 0, t, ht => D.formed h.2 t ht.1 ht.2
  | _, _ :: _, _, h, 0, t, ht => D.formed h.2.1 t ht.1 ht.2
  | _, _ :: _, _, h, _ + 1, _, ht => Follows.formed h.2.2.2 ht

theorem Follows.start_mem {c a : T} {l : List (T × O)} {p : ℕ → T → V} (h : Follows D Ev c a l p) :
    InGap c a l 0 a := by
  cases l with
  | nil => exact ⟨le_rfl, h.1⟩
  | cons => exact ⟨le_rfl, h.1⟩

theorem Follows.stop_mem {c : T} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V}, Follows D Ev c a l p →
    InGap c a l l.length c
  | _, [], _, h => ⟨h.1, le_rfl⟩
  | _, _ :: l, _, h => Follows.stop_mem (l := l) h.2.2.2

theorem Follows.exists_hist {c : T} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V}, Follows D Ev c a l p →
    ∃ h : Hist D Ev a c (p 0 a) (p l.length c), h.stepList = stepsOf l p ∧ h.ops = l ∧
      ∀ n t v, h.VisitsAfter n t v ↔ InGap c a l n t ∧ v = p n t
  | a, [], p, h => by
    refine ⟨.seg (p 0) h.1 h.2 rfl (.done c _ (D.formed h.2 c h.1 le_rfl)), rfl, rfl, fun n t v => ?_⟩
    cases n with
    | zero =>
      simp only [Hist.VisitsAfter, InGap, true_and]
      refine ⟨?_, .inl⟩
      rintro (h' | ⟨rfl, rfl⟩)
      exacts [h', ⟨⟨h.1, le_rfl⟩, rfl⟩]
    | succ n => simp [Hist.VisitsAfter, InGap]
  | a, e :: l, p, h => by
    obtain ⟨r, h1, h2, h3⟩ := Follows.exists_hist h.2.2.2
    refine ⟨.seg (p 0) h.1 h.2.1 rfl (.evt e.2 h.2.2.1 r), congrArg (_ :: ·) h1, congrArg (_ :: ·) h2, fun n t v => ?_⟩
    cases n with
    | zero =>
      simp only [Hist.VisitsAfter, InGap, true_and]
      refine ⟨?_, .inl⟩
      rintro (h' | ⟨rfl, rfl⟩)
      exacts [h', ⟨⟨h.1, le_rfl⟩, rfl⟩]
    | succ n => simp [Hist.VisitsAfter, InGap, h3]

end Preorder

theorem Hist.exists_follows [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}
    (hΦ : ∀ o x z, Ev o x z → D.Φ x) {a c : T} {x y : V}
    (h : Hist D Ev a c x y) : ∃ p, Follows D Ev c a h.ops p ∧ p 0 a = x ∧ p h.ops.length c = y ∧
      h.stepList = stepsOf h.ops p ∧ ∀ n t v, h.VisitsAfter n t v ↔ InGap c a h.ops n t ∧ v = p n t := by
  classical
  induction h with
  | done a x hx =>
    refine ⟨fun _ _ => x, ⟨le_rfl, D.unit a x hx⟩, rfl, rfl, rfl, fun n t v => ?_⟩
    cases n with
    | zero => exact ⟨fun h => ⟨⟨h.2.1.ge, h.2.1.le⟩, h.2.2⟩, fun h => ⟨rfl, h.1.2.antisymm h.1.1, h.2⟩⟩
    | succ n => simp [VisitsAfter, ops, InGap]
  | @evt a c x z y o ho r ih =>
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := ih
    let q : ℕ → T → V := fun n => n.casesOn (fun _ => x) p
    refine ⟨q, ⟨le_rfl, D.unit a x (hΦ _ _ _ ho), ?_, h1⟩, rfl, h3, ?_, fun n t v => ?_⟩
    · show Ev o x (p 0 a)
      rwa [h2]
    · show _ = Step.mk a o x (p 0 a) :: _
      rw [h2, stepList, h4]
    · cases n with
      | zero => exact ⟨fun h => ⟨⟨h.1.ge, h.1.le⟩, h.2⟩, fun h => ⟨h.1.2.antisymm h.1.1, h.2⟩⟩
      | succ n => exact h5 n t v
  | @seg a b c x y f hab hf hx r ih =>
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := ih
    -- the first gap of `r` is prolonged to the left by `f`
    let g : T → V := (Iic b).piecewise f (p 0)
    have gl {t} (ht : t ≤ b) : g t = f t := piecewise_eq_of_mem _ _ _ ht
    have gr {t} (ht : b ≤ t) : g t = p 0 t := by
      rcases ht.eq_or_lt with rfl | ht
      · exact (gl le_rfl).trans h2.symm
      · exact piecewise_eq_of_notMem _ _ _ ht.not_ge
    have hg {d} (hbd : b ≤ d) (hp : D.L.Adm b d (p 0)) : D.L.Adm a d g :=
      (D.L.adm_piecewise_iff hab hbd h2.symm).2 ⟨hf, hp⟩
    have vis {d t v} (hbd : b ≤ d) : ((a ≤ t ∧ t ≤ b) ∧ v = f t) ∨ ((b ≤ t ∧ t ≤ d) ∧ v = p 0 t) ↔
        (a ≤ t ∧ t ≤ d) ∧ v = g t := by
      constructor
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        exacts [⟨⟨h.1, h.2.trans hbd⟩, (gl h.2).symm⟩, ⟨⟨hab.trans h.1, h.2⟩, (gr h.1).symm⟩]
      · rintro ⟨h, rfl⟩
        rcases le_total t b with h' | h'
        exacts [.inl ⟨⟨h.1, h'⟩, gl h'⟩, .inr ⟨⟨h', h.2⟩, gr h'⟩]
    refine ⟨fun n => n.casesOn g fun n => p (n + 1), ?_⟩
    simp only [ops, stepList]
    generalize r.ops = l at h1 h3 h4 h5
    cases l with
    | nil =>
      refine ⟨⟨hab.trans h1.1, hg h1.1 h1.2⟩, (gl hab).trans hx, (gr h1.1).trans h3, h4, fun n t v => ?_⟩
      cases n with
      | zero => simp only [VisitsAfter, h5, InGap, true_and]; exact vis h1.1
      | succ n => simp [VisitsAfter, h5, InGap]
    | cons e l =>
      refine ⟨⟨hab.trans h1.1, hg h1.1 h1.2.1, ?_, h1.2.2.2⟩, (gl hab).trans hx, h3, ?_, fun n t v => ?_⟩
      · show Ev _ (g _) _
        rw [gr h1.1]; exact h1.2.2.1
      · rw [h4]
        show Step.mk _ _ _ _ :: _ = Step.mk _ _ (g _) _ :: _
        rw [gr h1.1]; rfl
      · cases n with
        | zero => simp only [VisitsAfter, h5, InGap, true_and]; exact vis h1.1
        | succ n => simp [VisitsAfter, h5, InGap]

end One

section Joint
variable {T : Type u} {O : Type w} {ι : Type*} {V : ι → Type v}

/-- Each part follows its own law, and `C` binds the values of the parts at every instant. -/
def SegmentLaw.pi [LinearOrder T] (D : ∀ i, SegmentLaw T (V i)) (C : (∀ i, V i) → Prop) :
    SegmentLaw T (∀ i, V i) where
  L :=
    { Adm := fun a b p => (∀ i, (D i).L.Adm a b fun t => p t i) ∧ ∀ t, a ≤ t → t ≤ b → C (p t)
      ext := fun h hp => ⟨fun i => (D i).L.ext (fun t h1 h2 => congrFun (h t h1 h2) i) (hp.1 i),
        fun t h1 h2 => h t h1 h2 ▸ hp.2 t h1 h2⟩
      glue := fun hab hbc h₁ h₂ => ⟨fun i => (D i).L.glue hab hbc (h₁.1 i) (h₂.1 i),
        fun t h1 h2 => (le_total t _).elim (h₁.2 t h1) fun h => h₂.2 t h h2⟩
      mono := fun h1 h2 h3 hp => ⟨fun i => (D i).L.mono h1 h2 h3 (hp.1 i),
        fun t t1 t2 => hp.2 t (h1.trans t1) (t2.trans h3)⟩ }
  Φ x := (∀ i, (D i).Φ (x i)) ∧ C x
  formed h t h1 h2 := ⟨fun i => (D i).formed (h.1 i) t h1 h2, h.2 t h1 h2⟩
  unit a _ hx := ⟨fun i => (D i).unit a _ (hx.1 i), fun _ _ _ => hx.2⟩

/-- All parts take part in the operation at once, `i` by `Ev i`, and `C` holds before and after.  A part that an
operation does not concern takes part by keeping its value. -/
def piStep (Ev : ∀ i, O → V i → V i → Prop) (C : (∀ i, V i) → Prop) (o : O) (x y : ∀ i, V i) : Prop :=
  C x ∧ C y ∧ ∀ i, Ev i o (x i) (y i)

variable [LinearOrder T] {D : ∀ i, SegmentLaw T (V i)} {Ev : ∀ i, O → V i → V i → Prop} {C : (∀ i, V i) → Prop}

theorem follows_pi_iff [Nonempty ι] {c : T} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → ∀ i, V i},
    Follows (.pi D C) (piStep Ev C) c a l p ↔
      (∀ i, Follows (D i) (Ev i) c a l fun n t => p n t i) ∧ ∀ n t, InGap c a l n t → C (p n t)
  | a, [], p => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i => ⟨h1, h2 i⟩, fun | 0, t, ht => h3 t ht.1 ht.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(h1 (Classical.arbitrary ι)).1, fun i => (h1 i).2, fun t t1 t2 => h2 0 t ⟨t1, t2⟩⟩
  | a, e :: l, p => by
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      obtain ⟨h6, h7⟩ := follows_pi_iff.1 h5
      exact ⟨fun i => ⟨h1, h2 i, h4.2.2 i, h6 i⟩, fun | 0, t, ht => h3 t ht.1 ht.2 | n + 1, t, ht => h7 n t ht⟩
    · rintro ⟨h1, h2⟩
      have h3 : Follows (.pi D C) (piStep Ev C) c e.1 l fun n => p (n + 1) :=
        follows_pi_iff.2 ⟨fun i => (h1 i).2.2.2, fun n t ht => h2 (n + 1) t ht⟩
      have h4 := (h1 (Classical.arbitrary ι)).1
      exact ⟨h4, ⟨fun i => (h1 i).2.1, fun t t1 t2 => h2 0 t ⟨t1, t2⟩⟩,
        ⟨h2 0 _ ⟨h4, le_rfl⟩, h2 1 _ h3.start_mem, fun i => (h1 i).2.2.1⟩, h3⟩

theorem exists_joint_hist_iff [Nonempty ι] (hΦ : ∀ i o x z, Ev i o x z → (D i).Φ x) {a c : T} {x y : ∀ i, V i}
    {l : List (T × O)} (h : ∀ i, Hist (D i) (Ev i) a c (x i) (y i)) (hl : ∀ i, (h i).ops = l) :
    (∃ H : Hist (.pi D C) (piStep Ev C) a c x y, H.ops = l ∧
        ∀ n t v, H.VisitsAfter n t v ↔ ∀ i, (h i).VisitsAfter n t (v i)) ↔
      ∀ n t v, (∀ i, (h i).VisitsAfter n t (v i)) → C v := by
  constructor
  · rintro ⟨H, -, hH⟩ n t v hv
    have hJ (o : O) (x z : ∀ i, V i) (ho : piStep Ev C o x z) : (SegmentLaw.pi D C).Φ x :=
      ⟨fun i => hΦ i o _ _ (ho.2.2 i), ho.1⟩
    obtain ⟨p, h1, -, -, -, h2⟩ := H.exists_follows hJ
    obtain ⟨h3, rfl⟩ := (h2 n t v).1 ((hH n t v).2 hv)
    exact (h1.formed h3).2
  · intro hC
    choose p h1 h2 h3 _ h5 using fun i => (h i).exists_follows (hΦ i)
    simp only [hl] at h1 h3 h5
    have hp : Follows (.pi D C) (piStep Ev C) c a l fun n t i => p i n t :=
      follows_pi_iff.2 ⟨h1, fun n t ht => hC n t _ fun i => (h5 i n t (p i n t)).2 ⟨ht, rfl⟩⟩
    obtain ⟨H, -, h6, h7⟩ := hp.exists_hist
    obtain rfl : (fun i => p i 0 a) = x := funext h2
    obtain rfl : (fun i => p i l.length c) = y := funext h3
    refine ⟨H, h6, fun n t v => (h7 n t v).trans ?_⟩
    simp only [h5, funext_iff, forall_and, forall_const]

theorem follows_sigma_iff {κ : ι → Type*} {V : ∀ i, κ i → Type v} [Nonempty ι] [∀ i, Nonempty (κ i)]
    {D : ∀ i k, SegmentLaw T (V i k)} {Ev : ∀ i k, O → V i k → V i k → Prop} {C : ∀ i, (∀ k, V i k) → Prop}
    {C' : (∀ i k, V i k) → Prop} {a c : T} {l : List (T × O)} {p : ℕ → T → ∀ i k, V i k} :
    Follows (.pi (fun i => .pi (D i) (C i)) C') (piStep (fun i => piStep (Ev i) (C i)) C') c a l p ↔
      Follows (.pi (fun s : Σ i, κ i => D s.1 s.2) fun x => (∀ i, C i fun k => x ⟨i, k⟩) ∧ C' fun i k => x ⟨i, k⟩)
        (piStep (fun s => Ev s.1 s.2) fun x => (∀ i, C i fun k => x ⟨i, k⟩) ∧ C' fun i k => x ⟨i, k⟩) c a l
        fun n t s => p n t s.1 s.2 := by
  have : Nonempty (Σ i, κ i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  rw [follows_pi_iff, follows_pi_iff]
  simp only [follows_pi_iff]
  exact ⟨fun h => ⟨fun s => (h.1 s.1).1 s.2, fun n t ht => ⟨fun i => (h.1 i).2 n t ht, h.2 n t ht⟩⟩,
    fun h => ⟨fun i => ⟨fun k => h.1 ⟨i, k⟩, fun n t ht => (h.2 n t ht).1 i⟩, fun n t ht => (h.2 n t ht).2⟩⟩

end Joint

end Cascade.Histories.Time
