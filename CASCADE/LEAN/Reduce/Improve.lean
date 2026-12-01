import Reduce.Prepare

/-!
# Reduce.Improve — a scoped improvement theorem for the certified representation size

**`linkRBound_le_compile`**: for every supplied link, the size the reduced path certifies
(and then builds) is **never larger** than the exact size of the unreduced construction
(`Prep.Supply.compile`, which is `Prep.linkFml`) for the same slot on the same input.  The gated
case is `linkRBound_le_compile_gated`; the ungated case is `linkRBound_le_compile_ungated` (with
`ctxEdges_allAlways`, `cone_allAlways`, `back1_mono_static`, `compile_link_ungated_size`).  The gated
proof is structural:

* `Shrinks es' es` — `es'` is obtained from `es` by deleting edges and replacing the remaining
  edges by edges with the same endpoints and a gate whose formula is no larger.  Context resolution
  (`ctxEdges`) and the cone (a filter) both produce `Shrinks` (`shrinks_ctxEdges`,
  `Shrinks.filter`).
* the unrolled tree's size is monotone under `Shrinks` and under taking sub-lists of sources and
  targets (`gReach_size_mono`, `unrolledSize_mono`);
* the chosen plan's certified size is at most the unrolled size of the same view
  (`planBound_choose_le_unrolled`).

Scope.  This is an improvement theorem for **pre-grounding representation size** only.  It says
nothing about the solver's bound (`Reference.boundPolar`): `choosePlan` selects by representation size, and
nothing here prevents the selected plan from having a larger frontier bound than another plan on
the same reduced view.  There is no question-level corollary here.
-/

namespace Reduce
open Cascade Prep

/-- `es'` is a pointwise shrinking sub-selection of `es`. -/
inductive Shrinks : List GEdge → List GEdge → Prop
  | nil : Shrinks [] []
  | skip {es' es : List GEdge} (e : GEdge) : Shrinks es' es → Shrinks es' (e :: es)
  | keep {es' es : List GEdge} {e' e : GEdge} : e'.src = e.src → e'.dst = e.dst →
      e'.gate.toFml.size ≤ e.gate.toFml.size → Shrinks es' es → Shrinks (e' :: es') (e :: es)

theorem Shrinks.filter {es' es : List GEdge} (h : Shrinks es' es) (p : GEdge → Bool) :
    Shrinks (es'.filter p) es := by
  induction h with
  | nil => exact .nil
  | skip e _ ih => exact .skip e ih
  | @keep es' es e' e h1 h2 h3 _ ih =>
    rw [List.filter_cons]
    split
    · exact .keep h1 h2 h3 ih
    · exact .skip e ih

theorem size_always_le (g : Gate) : Gate.always.toFml.size ≤ g.toFml.size := by
  cases g <;> simp [Gate.toFml, Fml.size]

theorem ctxEdge_shrink {K : List Lit} {e e' : GEdge} (h : ctxEdge K e = some e') :
    e'.src = e.src ∧ e'.dst = e.dst ∧ e'.gate.toFml.size ≤ e.gate.toFml.size := by
  unfold ctxEdge at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl, size_always_le e.gate⟩
  · injection h with h; subst h; exact ⟨rfl, rfl, le_refl _⟩

theorem shrinks_ctxEdges (K : List Lit) : ∀ es : List GEdge, Shrinks (ctxEdges K es) es
  | [] => .nil
  | e :: es => by
    have ih := shrinks_ctxEdges K es
    unfold ctxEdges at ih ⊢
    rw [List.filterMap_cons]
    cases hc : ctxEdge K e with
    | none => exact .skip e ih
    | some e' =>
      obtain ⟨h1, h2, h3⟩ := ctxEdge_shrink hc
      exact .keep h1 h2 h3 ih

/-! ## Monotonicity of the unrolled tree -/

/-- One supplied edge's step out of blob `a`. -/
def stepOf (n : Nat) (a : Fin n) (e : GEdge) : Option (Gate × Fin n) :=
  if e.src == a.val then (toFin? n e.dst).map (fun m => (e.gate, m)) else none

theorem stepsFrom_eq (n : Nat) (a : Fin n) : ∀ es : List GEdge,
    stepsFrom n es a = es.filterMap (stepOf n a)
  | [] => rfl
  | e :: es => by
    have ih := stepsFrom_eq n a es
    unfold stepsFrom at ih ⊢
    by_cases h : (e.src == a.val) = true
    · rw [List.filter_cons, if_pos h, List.filterMap_cons, List.filterMap_cons, ih]
      simp only [stepOf, h, ite_true]
    · rw [List.filter_cons, if_neg h, List.filterMap_cons, ih]
      simp only [stepOf, h, Bool.false_eq_true, ite_false]

theorem sum_filterMap_eq {α β : Type} (f : α → Option β) (g : β → Nat) : ∀ l : List α,
    ((l.filterMap f).map g).sum = (l.map (fun x => (f x).elim 0 g)).sum
  | [] => rfl
  | x :: l => by
    have ih := sum_filterMap_eq f g l
    rw [List.filterMap_cons]
    cases hx : f x with
    | none => simp only [List.map_cons, List.sum_cons, hx, Option.elim, ih, Nat.zero_add]
    | some b => simp only [List.map_cons, List.sum_cons, hx, Option.elim, ih]

/-- One edge's contribution to the weighted step sum out of `a`. -/
def stepW (n : Nat) (a : Fin n) (w : Fin n → Nat) (e : GEdge) : Nat :=
  (stepOf n a e).elim 0 (fun p => p.1.toFml.size + w p.2 + 2)

theorem stepW_le {n : Nat} (a : Fin n) (w' w : Fin n → Nat) (hw : ∀ m, w' m ≤ w m) {e' e : GEdge}
    (h1 : e'.src = e.src) (h2 : e'.dst = e.dst) (h3 : e'.gate.toFml.size ≤ e.gate.toFml.size) :
    stepW n a w' e' ≤ stepW n a w e := by
  unfold stepW stepOf
  rw [h1, h2]
  by_cases hc : (e.src == a.val) = true
  · rw [if_pos hc, if_pos hc]
    cases toFin? n e.dst with
    | none => simp [Option.elim]
    | some m => simp only [Option.map, Option.elim]; have := hw m; omega
  · rw [if_neg hc, if_neg hc]; simp [Option.elim]

theorem shrinks_sum_le (c' c : GEdge → Nat)
    (hc : ∀ e' e : GEdge, e'.src = e.src → e'.dst = e.dst →
      e'.gate.toFml.size ≤ e.gate.toFml.size → c' e' ≤ c e) :
    ∀ {es' es : List GEdge}, Shrinks es' es → (es'.map c').sum ≤ (es.map c).sum := by
  intro es' es h
  induction h with
  | nil => simp
  | skip e _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | @keep es' es e' e h1 h2 h3 _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hc e' e h1 h2 h3
    omega

/-- The weighted sum over the steps out of a blob is monotone under `Shrinks`, for pointwise
smaller weights. -/
theorem steps_sum_le {n : Nat} (a : Fin n) (w' w : Fin n → Nat) (hw : ∀ m, w' m ≤ w m)
    {es' es : List GEdge} (h : Shrinks es' es) :
      ((stepsFrom n es' a).map (fun p => p.1.toFml.size + w' p.2 + 2)).sum ≤
        ((stepsFrom n es a).map (fun p => p.1.toFml.size + w p.2 + 2)).sum := by
  rw [stepsFrom_eq, stepsFrom_eq, sum_filterMap_eq, sum_filterMap_eq]
  exact shrinks_sum_le (stepW n a w') (stepW n a w)
    (fun e' e h1 h2 h3 => stepW_le a w' w hw h1 h2 h3) h

theorem gReach_size_mono {n : Nat} {es' es : List GEdge} (h : Shrinks es' es) (z : Fin n) :
    ∀ (k : Nat) (a : Fin n), (gReach n es' z k a).size ≤ (gReach n es z k a).size
  | 0, a => by simp [gReach]
  | k + 1, a => by
    simp only [gReach]
    by_cases hz : a = z
    · simp [hz, Fml.size]
    · rw [if_neg hz, if_neg hz, size_foldr_or, size_foldr_or, List.map_map, List.map_map]
      have key := steps_sum_le a (fun m => (gReach n es' z k m).size)
        (fun m => (gReach n es z k m).size) (gReach_size_mono h z k) h
      have e1 : ∀ (l : List (Gate × Fin n)) (E : List GEdge),
          (l.map ((fun φ : Fml => φ.size + 1) ∘
            (fun p : Gate × Fin n => Fml.and p.1.toFml (gReach n E z k p.2)))).sum =
          (l.map (fun p => p.1.toFml.size + (gReach n E z k p.2).size + 2)).sum := by
        intro l E
        exact congrArg List.sum (List.map_congr_left (fun p _ => rfl))
      rw [e1, e1]
      omega

theorem gReach1_size_mono {n : Nat} {es' es : List GEdge} (h : Shrinks es' es) (z : Fin n)
    (ℓ : Nat) (a : Fin n) : (gReach1 n es' z ℓ a).size ≤ (gReach1 n es z ℓ a).size := by
  cases ℓ with
  | zero => simp [gReach1, Fml.size]
  | succ k =>
    simp only [gReach1]
    rw [size_foldr_or, size_foldr_or, List.map_map, List.map_map]
    have key := steps_sum_le a (fun m => (gReach n es' z k m).size)
      (fun m => (gReach n es z k m).size) (gReach_size_mono h z k) h
    have e1 : ∀ (l : List (Gate × Fin n)) (E : List GEdge),
        (l.map ((fun φ : Fml => φ.size + 1) ∘
          (fun p : Gate × Fin n => Fml.and p.1.toFml (gReach n E z k p.2)))).sum =
        (l.map (fun p => p.1.toFml.size + (gReach n E z k p.2).size + 2)).sum := by
      intro l E
      exact congrArg List.sum (List.map_congr_left (fun p _ => rfl))
    rw [e1, e1]
    omega

/-- Sums over a sub-list with pointwise smaller terms. -/
theorem sum_sublist_le {α : Type} {l' l : List α} (h : l'.Sublist l) (f' f : α → Nat)
    (hf : ∀ x, f' x ≤ f x) : (l'.map f').sum ≤ (l.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; have := hf a; omega

/-- The unrolled size as an explicit double sum of tree sizes. -/
theorem unrolledSize_eq (O : Org) (V : View O) :
    unrolledSize O V =
      (V.tgt.map (fun z => (V.src.map (fun a => (gReach1 O.n V.es z V.ℓ a).size + 5)).sum)).sum + 1 := by
  unfold unrolledSize
  congr 1
  congr 1
  apply List.map_congr_left
  intro z _
  simp only
  congr 1
  apply List.map_congr_left
  intro a _
  rw [reach1Size_eq]

/-- **Monotonicity of the exact unrolled size** under shrinking edges and sub-lists of
endpoints (same organization, same step bound). -/
theorem unrolledSize_mono (O : Org) (V' V : View O) (he : Shrinks V'.es V.es) (hl : V'.ℓ = V.ℓ)
    (hs : V'.src.Sublist V.src) (ht : V'.tgt.Sublist V.tgt) :
    unrolledSize O V' ≤ unrolledSize O V := by
  rw [unrolledSize_eq, unrolledSize_eq, hl]
  have := sum_sublist_le ht
    (fun z => (V'.src.map (fun a => (gReach1 O.n V'.es z V.ℓ a).size + 5)).sum)
    (fun z => (V.src.map (fun a => (gReach1 O.n V.es z V.ℓ a).size + 5)).sum)
    (fun z => sum_sublist_le hs _ _ (fun a => by
      have := gReach1_size_mono he z V.ℓ a; omega))
  omega

/-! ## The chosen plan is never worse than the unrolled plan on the same view -/

theorem sum_ge_const {α : Type} (c : Nat) (f : α → Nat) (hf : ∀ x, c ≤ f x) :
    ∀ l : List α, l.length * c ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    have := sum_ge_const c f hf l; have := hf x
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]; omega

theorem unrolledSize_ge (O : Org) (V : View O) :
    5 * (V.src.length * V.tgt.length) + 1 ≤ unrolledSize O V := by
  rw [unrolledSize_eq]
  have h1 : ∀ z, V.src.length * 5 ≤
      (V.src.map (fun a => (gReach1 O.n V.es z V.ℓ a).size + 5)).sum :=
    fun z => sum_ge_const 5 _ (fun a => by omega) V.src
  have h2 := sum_ge_const (V.src.length * 5) _ h1 V.tgt
  have : V.tgt.length * (V.src.length * 5) = 5 * (V.src.length * V.tgt.length) := by ring
  omega

theorem planBound_choose_le_unrolled (O : Org) (V : View O) :
    planBound O V (choosePlan O V) ≤ unrolledSize O V := by
  unfold choosePlan
  split
  · simp only [planBound]
    have h1 := frontierPairs_length O V
    have h2 := unrolledSize_ge O V
    have : V.tgt.length * V.src.length = V.src.length * V.tgt.length := Nat.mul_comm _ _
    rw [this] at h1
    generalize V.src.length * V.tgt.length = m at h1 h2
    omega
  · split
    · simp [planBound]
    · simp only [planBound]; omega

/-! ## The scoped improvement theorem -/

theorem region_sublist (I : Input) (dm : Descent) : ∀ t : Tm, (region I dm t).Sublist (ends I.org dm)
  | .d _ => List.filter_sublist
  | .v _ => List.Sublist.refl _

/-- **The reduced path's certified slot size never exceeds the unreduced construction's exact
size**, for every gated link, input and pair of arguments. -/
theorem linkRBound_le_compile_gated (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    (t u : Tm) (h : allAlways (dm.edgesOf I.org edges) = false) :
    linkRBound I edges ℓ dm t u ≤ ((Supply.link edges ℓ dm).compile I [t, u]).size := by
  rw [compile_link_gated_size I edges ℓ dm t u h]
  unfold linkRBound
  simp only
  refine (planBound_choose_le_unrolled _ _).trans ?_
  apply unrolledSize_mono
  · show Shrinks (cone I.org.n (ctxEdges (known I) (dm.edgesOf I.org edges)) _ _ ℓ)
      (dm.edgesOf I.org edges)
    unfold cone
    exact Shrinks.filter (shrinks_ctxEdges _ _) _
  · rfl
  · exact region_sublist I dm t
  · exact region_sublist I dm u

/-! ## The ungated case -/

theorem ctxEdges_allAlways (K : List Lit) (es : List GEdge) (h : allAlways es = true) :
    allAlways (ctxEdges K es) = true := by
  unfold allAlways at *
  rw [List.all_eq_true] at *
  intro e he
  obtain ⟨e0, he0, hc⟩ := List.mem_filterMap.mp he
  have h0 := h e0 he0
  unfold ctxEdge at hc
  have hg : e0.gate = .always := by
    cases hh : e0.gate <;> simp_all [Gate.isAlways]
  rw [hg] at hc
  simp only [gEval3] at hc
  injection hc with hc
  subst hc
  rfl

theorem cone_allAlways (n : Nat) (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat)
    (h : allAlways es = true) : allAlways (cone n es S T ℓ) = true := by
  unfold allAlways at *
  rw [List.all_eq_true] at *
  intro e he
  exact h e (cone_sub n es S T ℓ e he)

/-- An arbitrary interpretation, used only to instantiate `mem_back1` for ungated edges. -/
def worldAny : World := ⟨fun _ => none, fun _ => false, fun _ _ => false⟩

theorem back1_mono_static {n : Nat} {es' es : List GEdge} (hsub : ∀ e ∈ es', e ∈ es)
    (h' : allAlways es' = true) (h : allAlways es = true) (z : Fin n) (ℓ : Nat) (a : Fin n)
    (ha : a ∈ back1 n es' z ℓ) : a ∈ back1 n es z ℓ := by
  obtain ⟨j, h1, h2, hw⟩ := (mem_back1 worldAny h' z ℓ a).mp ha
  exact (mem_back1 worldAny h z ℓ a).mpr ⟨j, h1, h2, gwalk_mono hsub hw⟩

theorem nodup_finRange_filter (n : Nat) (p : Fin n → Bool) : ((List.finRange n).filter p).Nodup :=
  (List.nodup_finRange n).filter p

theorem region_nodup (I : Input) (dm : Descent) (t : Tm) : (region I dm t).Nodup := by
  cases t with
  | v _ => exact nodup_finRange_filter _ _
  | d _ => exact (nodup_finRange_filter _ _).filter _

theorem compile_link_ungated_size (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent) (t u : Tm)
    (h : allAlways (dm.edgesOf I.org edges) = true) :
    ((Supply.link edges ℓ dm).compile I [t, u]).size =
      4 * (linkPairs I.org (dm.edgesOf I.org edges) ℓ dm).length + 1 := by
  show (linkFml I.org edges ℓ dm t u).size = _
  unfold linkFml
  rw [size_foldr_or, List.map_map]
  have : ∀ p ∈ linkPairs I.org (dm.edgesOf I.org edges) ℓ dm,
      ((fun φ : Fml => φ.size + 1) ∘ linkTest I.org (dm.edgesOf I.org edges) ℓ t u) p = 4 :=
    fun p _ => by simp [linkTest_static h, Fml.size]
  rw [List.map_congr_left this, Cascade.Frontier.Problem.sum_map_const_nat]
  ring

theorem ctxEdges_sub_of_allAlways (K : List Lit) (es : List GEdge) (h : allAlways es = true) :
    ∀ e ∈ ctxEdges K es, e ∈ es := by
  intro e he
  obtain ⟨e0, he0, hc⟩ := List.mem_filterMap.mp he
  have h0 := List.all_eq_true.mp h e0 he0
  have hg : e0.gate = .always := by
    cases hh : e0.gate <;> simp_all [Gate.isAlways]
  unfold ctxEdge at hc
  rw [hg] at hc
  simp only [gEval3] at hc
  injection hc with hc
  subst hc
  have : e0 = ⟨e0.src, e0.dst, .always⟩ := by cases e0; simp_all
  rw [← this]; exact he0

/-- The ungated case: the reduced path takes the frontier plan, whose joined pairs are a
duplicate-free sub-selection of the unreduced construction's pairs. -/
theorem linkRBound_le_compile_ungated (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    (t u : Tm) (h : allAlways (dm.edgesOf I.org edges) = true) :
    linkRBound I edges ℓ dm t u ≤ ((Supply.link edges ℓ dm).compile I [t, u]).size := by
  rw [compile_link_ungated_size I edges ℓ dm t u h]
  have hr : allAlways (reduceView I edges ℓ dm t u).es = true :=
    cone_allAlways _ _ _ _ _ (ctxEdges_allAlways _ _ h)
  have hsub : ∀ e ∈ (reduceView I edges ℓ dm t u).es, e ∈ dm.edgesOf I.org edges := fun e he =>
    ctxEdges_sub_of_allAlways _ _ h e (cone_sub _ _ _ _ _ e he)
  unfold linkRBound
  simp only
  unfold choosePlan
  rw [if_pos hr]
  simp only [planBound]
  suffices hp : (frontierPairs I.org (reduceView I edges ℓ dm t u)).length ≤
      (linkPairs I.org (dm.edgesOf I.org edges) ℓ dm).length by omega
  unfold frontierPairs
  rw [linkPairs_static h, List.length_flatMap, List.length_flatMap]
  simp only [List.length_map]
  have key : ∀ z : Fin I.org.n,
      ((reduceView I edges ℓ dm t u).src.filter
        (fun a => decide (a ∈ back1 I.org.n (reduceView I edges ℓ dm t u).es z
          (reduceView I edges ℓ dm t u).ℓ))).length ≤
      ((back1 I.org.n (dm.edgesOf I.org edges) z ℓ).filter (dm.allows I.org)).length := by
    intro z
    apply List.Subperm.length_le
    apply List.subperm_of_subset ((region_nodup I dm t).filter _)
    intro a ha
    rw [List.mem_filter] at ha ⊢
    obtain ⟨haS, haB⟩ := ha
    simp only [decide_eq_true_eq] at haB
    exact ⟨back1_mono_static hsub hr h z ℓ a haB,
      (Descent.allows_iff I.org dm a).mpr (allows_of_mem_region haS)⟩
  exact sum_sublist_le (region_sublist I dm u) _ _ key

/-- **The scoped improvement theorem, with no scope hypothesis**: for every supplied link, the
reduced path's certified slot size never exceeds the unreduced construction's exact size. -/
theorem linkRBound_le_compile (I : Input) (edges : List GEdge) (ℓ : Nat) (dm : Descent)
    (t u : Tm) :
    linkRBound I edges ℓ dm t u ≤ ((Supply.link edges ℓ dm).compile I [t, u]).size := by
  cases h : allAlways (dm.edgesOf I.org edges)
  · exact linkRBound_le_compile_gated I edges ℓ dm t u h
  · exact linkRBound_le_compile_ungated I edges ℓ dm t u h

end Reduce
