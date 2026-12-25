import Mathlib.Tactic
import CascadeMemory.Histories.JointReturns.ManyPartCuts
import CascadeMemory.Dynamics.Composition.JointReturn

/-!
# Realizing ordered consistent cuts by one joint word

Two components have alphabets `A` and `B` (predicates on a label type `L`); the shared letters are those satisfying
both.  The local words are `u` (over `A`) and `v` (over `B`).

* `Realizes A B w u v`: `w` is a joint word over `A ∪ B` whose projections are `u` and `v`.
* `IsCut u v c`: `c.1 ≤ u.length ∧ c.2 ≤ v.length`.
* `ConsistentCut A B u v c`: a cut whose prefixes have equal shared projections (the
  projection to `A ∩ B`, `proj (fun a => A a ∧ B a)`).
* `cutAt A B w k`: the cut reached by the prefix `w.take k`.
* `PassesThrough A B w u v c`: some prefix `w.take k` (`k ≤ w.length`) projects to
  `(u.take c.1, v.take c.2)`.

**Results.**
1. `realize_two_cuts`: two componentwise-ordered consistent cuts of a joinable pair are passed
   through by one realizing joint word.
2. `realize_chain` (pairwise comparable finite family, any list order), from
   `ManyPartCuts.exists_history_through_iff` for the parts `twoParts A B`.
3. `exists_word_pair_iff`: for any relation `R` on cuts, some realizing joint word reaches two cuts in the relation `R`
   one after the other iff there are two consistent cuts `c₁ < c₂` with `R c₁ c₂`.
   `joint_return_iff` is the case of equal local states: with local state sequences `sA`, `sB`, some realizing joint
   word revisits a pair of local states at two distinct prefixes iff there are two distinct, componentwise ordered
   consistent cuts with equal `A`-state and equal `B`-state.
4. Converse (`consistent_of_passes`, `comparable_of_passes`, `exists_realizing_through_iff`):
   every cut passed through is consistent, and any two cuts passed through by one word are
   comparable.  Neither condition is automatic (`Examples.SharedLetters.incomparable`,
   `Examples.SharedLetters.inconsistent`); incomparable cuts need a letter in each word (`incomparable_needs_letters`),
   an inconsistent cut a letter in one of them (`inconsistent_needs_letter`).
-/

set_option autoImplicit false

open Cascade.Histories.JointReturns (exists_merge_iff proj proj_append proj_cons_neg proj_cons_pos proj_nil
  proj_of_all proj_proj)

namespace Cascade.Histories.JointReturns.OrderedCuts

/-! ## Shared projections, realization, cuts -/

section
variable {L : Type*} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

theorem proj_proj_eq_shared (w : List L) : proj B (proj A w) = proj (fun a => A a ∧ B a) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hA : A a
    · by_cases hB : B a
      · rw [proj_cons_pos A hA, proj_cons_pos B hB,
          proj_cons_pos (fun c => A c ∧ B c) (show A a ∧ B a from ⟨hA, hB⟩), ih]
      · rw [proj_cons_pos A hA, proj_cons_neg B hB,
          proj_cons_neg (fun c => A c ∧ B c) (show ¬ (A a ∧ B a) from fun h => hB h.2), ih]
    · rw [proj_cons_neg A hA,
        proj_cons_neg (fun c => A c ∧ B c) (show ¬ (A a ∧ B a) from fun h => hA h.1), ih]

theorem shared_eq_proj_right {x : List L} (hx : ∀ a ∈ x, A a) : proj (fun a => A a ∧ B a) x = proj B x := by
  rw [← proj_proj_eq_shared, proj_of_all A hx]

theorem shared_eq_proj_left {x : List L} (hx : ∀ b ∈ x, B b) : proj (fun a => A a ∧ B a) x = proj A x := by
  have e : proj (fun a => A a ∧ B a) x = proj (fun a => B a ∧ A a) x := proj_congr _ _ (fun _ _ => and_comm)
  rw [e, ← proj_proj_eq_shared B A, proj_of_all B hx]

theorem shared_proj_left (x : List L) : proj (fun a => A a ∧ B a) (proj A x) = proj (fun a => A a ∧ B a) x := by
  rw [shared_eq_proj_right A B (fun a ha => ((mem_proj A).1 ha).2), proj_proj_eq_shared]

theorem shared_proj_right (x : List L) : proj (fun a => A a ∧ B a) (proj B x) = proj (fun a => A a ∧ B a) x := by
  rw [shared_eq_proj_left A B (fun a ha => ((mem_proj B).1 ha).2), ← proj_proj,
    proj_proj_eq_shared]

/-- `w` is a joint word over `A ∪ B` realizing the local words `u` and `v`. -/
def Realizes (w u v : List L) : Prop :=
  (∀ a ∈ w, A a ∨ B a) ∧ proj A w = u ∧ proj B w = v

/-- A cut of `(u, v)`. -/
def IsCut (u v : List L) (c : ℕ × ℕ) : Prop := c.1 ≤ u.length ∧ c.2 ≤ v.length

/-- A consistent cut: a cut whose two prefixes have the same shared projection. -/
def ConsistentCut (u v : List L) (c : ℕ × ℕ) : Prop :=
  IsCut u v c ∧ proj (fun a => A a ∧ B a) (u.take c.1) = proj (fun a => A a ∧ B a) (v.take c.2)

/-- `w` passes through the cut `c`: some prefix of `w` projects to the two prefixes. -/
def PassesThrough (w u v : List L) (c : ℕ × ℕ) : Prop :=
  ∃ k ≤ w.length, proj A (w.take k) = u.take c.1 ∧ proj B (w.take k) = v.take c.2

theorem exists_realizes {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (h : proj B u = proj A v) : ∃ w, Realizes A B w u v := by
  obtain ⟨w, h1, h2⟩ := (exists_merge_iff A B u v hu hv).2 h
  refine ⟨proj (fun a => A a ∨ B a) w, ?_, ?_, ?_⟩
  · intro a ha
    exact ((mem_proj _).1 ha).2
  · rw [proj_proj_of_imp A _ (fun _ _ h => Or.inl h), h1]
  · rw [proj_proj_of_imp B _ (fun _ _ h => Or.inr h), h2]

theorem consistent_of_passes {w u v : List L} {c : ℕ × ℕ} (hcut : IsCut u v c)
    (hp : PassesThrough A B w u v c) : ConsistentCut A B u v c := by
  obtain ⟨k, -, h1, h2⟩ := hp
  refine ⟨hcut, ?_⟩
  rw [← h1, ← h2, shared_proj_left, shared_proj_right]

theorem comparable_of_passes {w u v : List L} {c d : ℕ × ℕ}
    (hc : IsCut u v c) (hd : IsCut u v d)
    (pc : PassesThrough A B w u v c) (pd : PassesThrough A B w u v d) : c ≤ d ∨ d ≤ c := by
  obtain ⟨k, -, hk1, hk2⟩ := pc
  obtain ⟨l, -, hl1, hl2⟩ := pd
  have key : ∀ (k l : ℕ) (c d : ℕ × ℕ), IsCut u v c → k ≤ l →
      proj A (w.take k) = u.take c.1 → proj B (w.take k) = v.take c.2 →
      proj A (w.take l) = u.take d.1 → proj B (w.take l) = v.take d.2 → c ≤ d := by
    intro k l c d hc hkl h1 h2 h3 h4
    have p1 := (proj_take_prefix A w hkl).length_le
    have p2 := (proj_take_prefix B w hkl).length_le
    rw [h1, h3, List.length_take_of_le hc.1] at p1
    rw [h2, h4, List.length_take_of_le hc.2] at p2
    simp only [List.length_take] at p1 p2
    exact Prod.le_def.2 ⟨le_trans p1 (min_le_left _ _), le_trans p2 (min_le_left _ _)⟩
  rcases le_total k l with h | h
  · exact Or.inl (key k l c d hc h hk1 hk2 hl1 hl2)
  · exact Or.inr (key l k d c hd h hl1 hl2 hk1 hk2)

/-- The cut reached by the prefix `w.take k`. -/
def cutAt (w : List L) (k : ℕ) : ℕ × ℕ :=
  ((proj A (w.take k)).length, (proj B (w.take k)).length)

theorem proj_take_eq_A {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    proj A (w.take k) = u.take (cutAt A B w k).1 := by
  have : proj A (w.take k) <+: u := by rw [← hw.2.1]; exact (List.take_prefix k w).filter _
  exact List.prefix_iff_eq_take.1 this

theorem proj_take_eq_B {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    proj B (w.take k) = v.take (cutAt A B w k).2 := by
  have : proj B (w.take k) <+: v := by rw [← hw.2.2]; exact (List.take_prefix k w).filter _
  exact List.prefix_iff_eq_take.1 this

theorem isCut_cutAt {w u v : List L} (hw : Realizes A B w u v) (k : ℕ) :
    IsCut u v (cutAt A B w k) := by
  constructor
  · have := congrArg List.length (proj_take_eq_A A B hw k)
    simp only [List.length_take] at this; unfold cutAt at this ⊢; omega
  · have := congrArg List.length (proj_take_eq_B A B hw k)
    simp only [List.length_take] at this; unfold cutAt at this ⊢; omega

theorem passes_cutAt {w u v : List L} (hw : Realizes A B w u v) {k : ℕ} (hk : k ≤ w.length) :
    PassesThrough A B w u v (cutAt A B w k) :=
  ⟨k, hk, proj_take_eq_A A B hw k, proj_take_eq_B A B hw k⟩

theorem consistent_cutAt {w u v : List L} (hw : Realizes A B w u v) {k : ℕ} (hk : k ≤ w.length) :
    ConsistentCut A B u v (cutAt A B w k) :=
  consistent_of_passes A B (isCut_cutAt A B hw k) (passes_cutAt A B hw hk)

theorem cutAt_eq_of_passes {w u v : List L} {c : ℕ × ℕ} (hc : IsCut u v c) (h : PassesThrough A B w u v c) :
    ∃ k ≤ w.length, cutAt A B w k = c := by
  obtain ⟨k, hk, ha, hb⟩ := h
  exact ⟨k, hk, by simp [cutAt, ha, hb, List.length_take_of_le hc.1, List.length_take_of_le hc.2]⟩

theorem cutAt_mono (w : List L) {k l : ℕ} (h : k ≤ l) : cutAt A B w k ≤ cutAt A B w l :=
  ⟨(proj_take_prefix A w h).length_le, (proj_take_prefix B w h).length_le⟩

theorem exists_cutAt_lt {w u v : List L} {c₁ c₂ : ℕ × ℕ} (hc₁ : IsCut u v c₁) (hc₂ : IsCut u v c₂) (h : c₁ < c₂)
    (h₁ : PassesThrough A B w u v c₁) (h₂ : PassesThrough A B w u v c₂) :
    ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧ cutAt A B w k₁ = c₁ ∧ cutAt A B w k₂ = c₂ := by
  obtain ⟨k₁, -, rfl⟩ := cutAt_eq_of_passes A B hc₁ h₁
  obtain ⟨k₂, hk, rfl⟩ := cutAt_eq_of_passes A B hc₂ h₂
  exact ⟨k₁, k₂, not_le.1 fun hle => h.not_ge (cutAt_mono A B w hle), hk, rfl, rfl⟩

/-- The pair of local states after the prefix `w.take k`, read through the local state sequences
`sA` (state of `A` after `u.take i`) and `sB` (state of `B` after `v.take j`). -/
def jointState {X Y : Type*} (sA : ℕ → X) (sB : ℕ → Y) (w : List L) (k : ℕ) : X × Y :=
  (sA (proj A (w.take k)).length, sB (proj B (w.take k)).length)

theorem cut_ne_of_lt {w : List L} (hw : ∀ a ∈ w, A a ∨ B a) {k₁ k₂ : ℕ} (hlt : k₁ < k₂)
    (hk : k₂ ≤ w.length) :
    ((proj A (w.take k₁)).length, (proj B (w.take k₁)).length) ≠
      ((proj A (w.take k₂)).length, (proj B (w.take k₂)).length) := by
  intro heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have ht : w.take k₂ = w.take k₁ ++ (w.drop k₁).take (k₂ - k₁) := by
    rw [← List.take_add]; congr 1; omega
  have hy : (w.drop k₁).take (k₂ - k₁) ≠ [] := by
    intro hy0
    have := congrArg List.length hy0
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  rw [ht, proj_append, List.length_append] at h1 h2
  have hA : proj A ((w.drop k₁).take (k₂ - k₁)) = [] := List.length_eq_zero_iff.1 (by omega)
  have hB : proj B ((w.drop k₁).take (k₂ - k₁)) = [] := List.length_eq_zero_iff.1 (by omega)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hy
  have haw : a ∈ w := List.mem_of_mem_drop (List.mem_of_mem_take ha)
  rcases hw a haw with h | h
  · have : a ∈ proj A ((w.drop k₁).take (k₂ - k₁)) := (mem_proj A).2 ⟨ha, h⟩
    rw [hA] at this; simp at this
  · have : a ∈ proj B ((w.drop k₁).take (k₂ - k₁)) := (mem_proj B).2 ⟨ha, h⟩
    rw [hB] at this; simp at this

theorem cutAt_lt {w : List L} (hw : ∀ a ∈ w, A a ∨ B a) {k₁ k₂ : ℕ} (h : k₁ < k₂) (hk : k₂ ≤ w.length) :
    cutAt A B w k₁ < cutAt A B w k₂ :=
  lt_of_le_of_ne (cutAt_mono A B w h.le) (cut_ne_of_lt A B hw h hk)

end

section
variable {L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-! ### Two parts as the case `ι = Bool` of many -/

/-- The alphabets `A` and `B` as a family over `Bool`: `true` is the part with alphabet `A`. -/
def twoParts : Bool → L → Prop
  | true => A
  | false => B

instance : ∀ b, DecidablePred (twoParts A B b)
  | true => inferInstanceAs (DecidablePred A)
  | false => inferInstanceAs (DecidablePred B)

/-- The words `u` and `v` as a family over `Bool`. -/
def twoWords (u v : List L) : Bool → List L
  | true => u
  | false => v

/-- A pair of positions as a family over `Bool`. -/
def twoCut (c : ℕ × ℕ) : Bool → ℕ
  | true => c.1
  | false => c.2

section
variable {u v w : List L} {c d : ℕ × ℕ}

theorem twoCut_le : twoCut c ≤ twoCut d ↔ c ≤ d := by simp [Pi.le_def, twoCut, Prod.le_def, and_comm]

theorem consistentCut_two (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) :
    ManyPartCuts.ConsistentCut (twoParts A B) (twoWords u v) (twoCut c) ↔ ConsistentCut A B u v c := by
  have e : proj B (u.take c.1) = proj A (v.take c.2) ↔
      proj (fun a => A a ∧ B a) (u.take c.1) = proj (fun a => A a ∧ B a) (v.take c.2) := by
    rw [shared_eq_proj_right A B fun a ha => hu a (List.mem_of_mem_take ha),
      shared_eq_proj_left A B fun b hb => hv b (List.mem_of_mem_take hb)]
  constructor
  · exact fun h => ⟨⟨h.1 true, h.1 false⟩, e.1 (h.2 true false)⟩
  · rintro ⟨h, h'⟩
    refine ⟨Bool.forall_bool.2 ⟨h.2, h.1⟩, ?_⟩
    rintro (_ | _) (_ | _)
    exacts [rfl, (e.2 h').symm, e.2 h', rfl]

theorem cutAt_two (hw : Realizes A B w u v) (hc : IsCut u v c) {k : ℕ} :
    ManyPartCuts.cutAt (twoParts A B) w k = twoCut c ↔
      proj A (w.take k) = u.take c.1 ∧ proj B (w.take k) = v.take c.2 := by
  have h : ∀ i, proj (twoParts A B i) w = twoWords u v i := Bool.forall_bool.2 ⟨hw.2.2, hw.2.1⟩
  have a := ManyPartCuts.take_cutAt h k
  constructor
  · intro e; rw [e] at a; exact ⟨(a true).symm, (a false).symm⟩
  · rintro ⟨h1, h2⟩
    exact funext <| Bool.forall_bool.2 ⟨(congrArg List.length h2).trans (List.length_take_of_le hc.2),
      (congrArg List.length h1).trans (List.length_take_of_le hc.1)⟩

end

theorem realize_chain {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (cs : List (ℕ × ℕ))
    (hc : ∀ c ∈ cs, ConsistentCut A B u v c) (hcomp : ∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c) :
    ∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, PassesThrough A B w u v c := by
  classical
  rw [shared_eq_proj_right A B hu, shared_eq_proj_left A B hv] at hj
  obtain ⟨w₀, -, h1, h2⟩ := exists_realizes A B hu hv hj
  obtain ⟨w, hw, hC⟩ := (ManyPartCuts.exists_history_through_iff (A := twoParts A B) (u := twoWords u v)
    ⟨w₀, fun i _ => by cases i; exacts [h2, h1]⟩ (cs.toFinset.image twoCut)).2 (by
      simp only [Finset.forall_mem_image, List.mem_toFinset, consistentCut_two A B hu hv, twoCut_le]; exact ⟨hc, hcomp⟩)
  -- drop the letters nobody watches
  have hp : ∀ x : List L, proj A (proj (fun a => A a ∨ B a) x) = proj A x ∧
      proj B (proj (fun a => A a ∨ B a) x) = proj B x :=
    fun x => ⟨proj_proj_of_imp A _ fun _ _ => .inl, proj_proj_of_imp B _ fun _ _ => .inr⟩
  refine ⟨proj (fun a => A a ∨ B a) w, ⟨fun a ha => ((mem_proj _).1 ha).2, (hp w).1.trans (hw true),
    (hp w).2.trans (hw false)⟩, fun c h => ?_⟩
  obtain ⟨k, -, e⟩ := hC _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 h))
  have a := ManyPartCuts.take_cutAt hw k
  rw [e] at a
  have pre : proj (fun a => A a ∨ B a) (w.take k) <+: proj (fun a => A a ∨ B a) w := (List.take_prefix k w).filter _
  refine ⟨_, pre.length_le, ?_⟩
  rw [← List.prefix_iff_eq_take.1 pre, (hp _).1, (hp _).2]
  exact ⟨(a true).symm, (a false).symm⟩

theorem realize_two_cuts {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) {c₁ c₂ : ℕ × ℕ}
    (h₁ : ConsistentCut A B u v c₁) (h₂ : ConsistentCut A B u v c₂) (h₁₂ : c₁ ≤ c₂) :
    ∃ w, Realizes A B w u v ∧ PassesThrough A B w u v c₁ ∧ PassesThrough A B w u v c₂ := by
  simpa using realize_chain A B hu hv hj [c₁, c₂] (by simp [h₁, h₂]) (by simp [h₁₂])

theorem exists_realizing_through_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (cs : List (ℕ × ℕ))
    (hcut : ∀ c ∈ cs, IsCut u v c) :
    (∃ w, Realizes A B w u v ∧ ∀ c ∈ cs, PassesThrough A B w u v c) ↔
      (∀ c ∈ cs, ConsistentCut A B u v c) ∧ ∀ c ∈ cs, ∀ d ∈ cs, c ≤ d ∨ d ≤ c := by
  constructor
  · rintro ⟨w, -, hp⟩
    exact ⟨fun c h => consistent_of_passes A B (hcut c h) (hp c h),
      fun c h d h' => comparable_of_passes A B (hcut c h) (hcut d h') (hp c h) (hp d h')⟩
  · rintro ⟨hc, hcomp⟩
    exact realize_chain A B hu hv hj cs hc hcomp

theorem realize_cut_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) {c : ℕ × ℕ} (hcut : IsCut u v c) :
    (∃ w, Realizes A B w u v ∧ PassesThrough A B w u v c) ↔ ConsistentCut A B u v c := by
  have := exists_realizing_through_iff A B hu hv hj [c] (by simp [hcut])
  simp only [List.mem_singleton, forall_eq] at this
  rw [this]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl le_rfl⟩⟩

/-! ### Two cuts in a given relation, and possible joint return -/

theorem exists_word_pair_iff {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (R : ℕ × ℕ → ℕ × ℕ → Prop) :
    (∃ w, Realizes A B w u v ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧ R (cutAt A B w k₁) (cutAt A B w k₂)) ↔
      ∃ c₁ c₂, c₁ < c₂ ∧ ConsistentCut A B u v c₁ ∧ ConsistentCut A B u v c₂ ∧ R c₁ c₂ := by
  constructor
  · rintro ⟨w, hw, k₁, k₂, h, hk, r⟩
    exact ⟨_, _, cutAt_lt A B hw.1 h hk, consistent_cutAt A B hw (h.le.trans hk), consistent_cutAt A B hw hk, r⟩
  · rintro ⟨c₁, c₂, h, h₁, h₂, r⟩
    obtain ⟨w, hw, p₁, p₂⟩ := realize_two_cuts A B hu hv hj h₁ h₂ h.le
    obtain ⟨k₁, k₂, hlt, hk, rfl, rfl⟩ := exists_cutAt_lt A B h₁.1 h₂.1 h p₁ p₂
    exact ⟨w, hw, k₁, k₂, hlt, hk, r⟩

theorem joint_return_iff {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    (∃ w, Realizes A B w u v ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
        jointState A B sA sB w k₁ = jointState A B sA sB w k₂) ↔
      ∃ c₁ c₂ : ℕ × ℕ, c₁ ≤ c₂ ∧ c₁ ≠ c₂ ∧ ConsistentCut A B u v c₁ ∧
        ConsistentCut A B u v c₂ ∧ sA c₁.1 = sA c₂.1 ∧ sB c₁.2 = sB c₂.2 := by
  simpa only [lt_iff_le_and_ne, and_assoc, jointState, cutAt, Prod.mk.injEq] using
    exists_word_pair_iff A B hu hv hj fun c d => (sA c.1, sB c.2) = (sA d.1, sB d.2)

/-! ### Letters that a failure needs -/

theorem incomparable_needs_letters {u v : List L} {c d : ℕ × ℕ} (hc : IsCut u v c)
    (hd : IsCut u v d) (h1 : ¬ c ≤ d) (h2 : ¬ d ≤ c) : 1 ≤ u.length ∧ 1 ≤ v.length := by
  rw [Prod.le_def] at h1 h2
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  omega

theorem inconsistent_needs_letter {u v : List L} {c : ℕ × ℕ} (hc : IsCut u v c)
    (h : ¬ ConsistentCut A B u v c) : u ≠ [] ∨ v ≠ [] := by
  by_contra hh
  simp only [not_or, not_not] at hh
  obtain ⟨rfl, rfl⟩ := hh
  exact h ⟨hc, by simp⟩

end

namespace Examples.SharedLetters

/-- `A` is `{true}`, `B` is `{false}`: no shared letters. -/
def A : Bool → Prop := fun b => b = true
def B : Bool → Prop := fun b => b = false
instance : DecidablePred A := fun b => inferInstanceAs (Decidable (b = true))
instance : DecidablePred B := fun b => inferInstanceAs (Decidable (b = false))

theorem incomparable :
    ConsistentCut A B [true] [false] (1, 0) ∧ ConsistentCut A B [true] [false] (0, 1) ∧
    ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1) ∧ ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) ∧
    (Realizes A B [true, false] [true] [false] ∧ PassesThrough A B [true, false] [true] [false] (1, 0)) ∧
    (Realizes A B [false, true] [true] [false] ∧ PassesThrough A B [false, true] [true] [false] (0, 1)) ∧
    ¬ ∃ w, Realizes A B w [true] [false] ∧ PassesThrough A B w [true] [false] (1, 0) ∧
      PassesThrough A B w [true] [false] (0, 1) := by
  have c1 : ConsistentCut A B [true] [false] (1, 0) := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩; decide
  have c2 : ConsistentCut A B [true] [false] (0, 1) := by
    refine ⟨⟨by simp, by simp⟩, ?_⟩; decide
  have n1 : ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1) := by simp [Prod.le_def]
  have n2 : ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) := by simp [Prod.le_def]
  refine ⟨c1, c2, n1, n2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a _; cases a <;> simp [A, B]
    · decide
    · decide
  · exact ⟨1, by simp, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a _; cases a <;> simp [A, B]
    · decide
    · decide
  · exact ⟨1, by simp, by decide, by decide⟩
  · rintro ⟨w, -, p1, p2⟩
    rcases comparable_of_passes A B c1.1 c2.1 p1 p2 with h | h
    exacts [n1 h, n2 h]

/-! All letters shared: both alphabets are `all`, which every letter satisfies. -/
open Dynamics.Composition.Examples.ComponentsReturnWholeNever (all) in
theorem inconsistent :
    ¬ ConsistentCut all all [true] [true] (1, 0) ∧
    ¬ ∃ w, PassesThrough all all w [true] [true] (1, 0) := by
  have h : ¬ ConsistentCut all all [true] [true] (1, 0) := by
    rintro ⟨-, h⟩; revert h; decide
  exact ⟨h, fun ⟨w, hp⟩ => h (consistent_of_passes all all ⟨by simp, by simp⟩ hp)⟩

end Examples.SharedLetters

end Cascade.Histories.JointReturns.OrderedCuts
