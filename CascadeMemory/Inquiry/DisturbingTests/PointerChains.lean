import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# Pointer chains and unbounded decision counts

A chain of pairs of bits in which each level says which member of the next pair counts, and reading a member spoils
its sibling. The chain of length `k` can be settled with `n` decisions exactly when `k ≤ n` (`within_iff`), although
every effect is idempotent and all effects commute (`effect_idem`, `effect_comm`): what order decides is the readings.
When the first reading also gives the length, one strategy settles chains of every length and no number of decisions
does (`adaptive_and_not_within`): `Model.adaptive_iff_exists_within` needs its hypothesis that the readings are finite
in number.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Chain

variable {A : Type} {both : Bool}

/-- An opening datum and the pairs of bits, one pair at each level. -/
abbrev State (A : Type) := A × (ℕ → Bool → Bool)

/-- `none` reads the opening datum and changes nothing.  `some (j, s)` reads member `s` of the pair at level `j` and
clears its sibling, or the whole pair if `both`. -/
def model (A : Type) (both : Bool) : Model (State A) (Option (ℕ × Bool)) (A ⊕ Bool) where
  read
    | none, x => .inl x.1
    | some e, x => .inr (x.2 e.1 e.2)
  effect
    | none, x => x
    | some e, x => (x.1, fun i t => if i = e.1 ∧ (both = true ∨ t ≠ e.2) then false else x.2 i t)

/-- The bit reached from index `b` through `m` levels, from level `t` on. -/
def follow (p : ℕ → Bool → Bool) : ℕ → ℕ → Bool → Bool
  | _, 0, b => b
  | t, m + 1, b => follow p (t + 1) m (p t b)

/-- The end of the chain; the opening datum gives the length and the first index.  Later pairs bear on nothing. -/
def target (len : A → ℕ) (first : A → Bool) (x : State A) : Bool := follow x.2 0 (len x.1) (first x.1)

theorem effect_idem (e : Option (ℕ × Bool)) (x : State A) :
    (model A both).effect e ((model A both).effect e x) = (model A both).effect e x := by
  cases e with
  | none => rfl
  | some e => simp only [model]; congr 1; funext i t; split_ifs <;> rfl

theorem effect_comm (e e' : Option (ℕ × Bool)) (x : State A) :
    (model A both).effect e ((model A both).effect e' x) = (model A both).effect e' ((model A both).effect e x) := by
  cases e <;> cases e' <;> try rfl
  simp only [model]; congr 1; funext i t; split_ifs <;> rfl

private theorem follow_congr {p q : ℕ → Bool → Bool} {t m : ℕ} (h : ∀ i, t ≤ i → i < t + m → p i = q i) (b : Bool) :
    follow p t m b = follow q t m b := by
  induction m generalizing t b with
  | zero => rfl
  | succ m ih =>
    rw [follow, follow, h t le_rfl (by omega)]
    exact ih (fun i h₁ h₂ => h i (by omega) (by omega)) _

/-! ### Enough decisions -/

private theorem within_tail (m t : ℕ) (b : Bool) : (model A both).within m
    fun u v => follow u.2 t (m + 1) b ≠ follow v.2 t (m + 1) b := by
  induction m generalizing t b with
  | zero =>
    refine Model.fixed_of_branch_empty _ (some (t, b)) ?_
    rintro y u v ⟨x, x', h, hx, hx', -, -⟩
    exact h (Sum.inr_injective (hx.trans hx'.symm))
  | succ m ih =>
    refine Model.within_succ_of_branch _ (some (t, b)) fun y => ?_
    rcases y with a | y
    · exact Model.within_mono _ (by rintro u v ⟨x, x', h, hx, -⟩; cases hx) _ (Model.within_empty _ m)
    refine Model.within_mono _ ?_ m (ih (t + 1) y)
    rintro u v ⟨x, x', h, hx, hx', rfl, rfl⟩
    have hx : x.2 t b = y := Sum.inr_injective hx
    have hx' : x'.2 t b = y := Sum.inr_injective hx'
    change follow x.2 (t + 1) (m + 1) (x.2 t b) ≠ follow x'.2 (t + 1) (m + 1) (x'.2 t b) at h
    rw [hx, hx'] at h
    have key (x : State A) : follow ((model A both).effect (some (t, b)) x).2 (t + 1) (m + 1) y =
        follow x.2 (t + 1) (m + 1) y :=
      follow_congr (fun i h₁ _ => by funext s; simp [model, show i ≠ t by omega]) y
    simpa only [key] using h

private theorem within_opened {len : A → ℕ} {first : A → Bool} (a : A) :
    (model A both).within (len a - 1)
      ((model A both).branch (disagreements (fun _ => True) (target len first)) none (.inl a)) := by
  refine Model.within_mono _ ?_ _ (within_tail (len a - 1) 0 (first a))
  rintro u v ⟨x, x', ⟨-, -, h⟩, hx, hx', rfl, rfl⟩
  have hx : x.1 = a := Sum.inl_injective hx
  have hx' : x'.1 = a := Sum.inl_injective hx'
  rw [target, target, hx, hx'] at h
  cases hl : len a with
  | zero => simp [hl, follow] at h
  | succ n => rwa [hl] at h

/-! ### Too few decisions -/

/-- `z` with the pairs at the levels from `t` to `t + m` taken from `p`. -/
private def patch (z : State A) (t m : ℕ) (p : ℕ → Bool → Bool) : State A :=
  (z.1, fun i s => if t ≤ i ∧ i < t + m then p i s else z.2 i s)

/-- The pairs that agree with `z` elsewhere and are told apart by `m` levels from `t` on, starting from `y`. -/
private def Rest (z : State A) (t m : ℕ) (y : Bool) : Pairs (State A) :=
  fun u v => ∃ p q, follow p t m y ≠ follow q t m y ∧ u = patch z t m p ∧ v = patch z t m q

private theorem spoil {w : List (Option (ℕ × Bool))} {j : ℕ} {s : Bool} (h : some (j, s) ∈ w) :
    ∃ i, ∀ u v : State A, u.1 = v.1 → (∀ l t, (l = j → t = i) → u.2 l t = v.2 l t) →
      (model A both).run (preset w) u = (model A both).run (preset w) v ∧
        (model A both).final w u = (model A both).final w v := by
  induction w with
  | nil => cases h
  | cons e w ih =>
    by_cases he : ∃ i, e = some (j, i)
    · obtain ⟨i, rfl⟩ := he
      refine ⟨i, fun u v h₁ h₂ => ?_⟩
      have heff : (model A both).effect (some (j, i)) u = (model A both).effect (some (j, i)) v := by
        refine Prod.ext h₁ (funext₂ fun l t => ?_)
        simp only [model]
        split_ifs with hc
        · rfl
        · exact h₂ l t fun hl => by simpa [hl] using fun h' => hc ⟨hl, .inr h'⟩
      rw [Model.run_preset_cons, Model.run_preset_cons, Model.final_cons, Model.final_cons, heff]
      exact ⟨congrArg (· :: _) (congrArg Sum.inr (h₂ j i fun _ => rfl)), rfl⟩
    · obtain ⟨i, hi⟩ := ih ((List.mem_cons.1 h).resolve_left fun h' => he ⟨s, h'.symm⟩)
      refine ⟨i, fun u v h₁ h₂ => ?_⟩
      have hr : (model A both).read e u = (model A both).read e v := by
        rcases e with _ | ⟨l, t⟩
        · exact congrArg Sum.inl h₁
        · exact congrArg Sum.inr (h₂ l t fun hl => (he ⟨t, by rw [hl]⟩).elim)
      rw [Model.run_preset_cons, Model.run_preset_cons, hr, Model.final_cons, Model.final_cons]
      have := hi ((model A both).effect e u) ((model A both).effect e v) (by cases e <;> exact h₁) fun l t hl => by
        cases e with
        | none => exact h₂ l t hl
        | some e => simp only [model, h₂ l t hl]
      exact ⟨congrArg _ this.1, this.2⟩

private theorem run_patch {w : List (Option (ℕ × Bool))} {t m : ℕ} (h : ∀ j s, some (j, s) ∈ w → ¬ (t ≤ j ∧ j < t + m))
    (z : State A) (p : ℕ → Bool → Bool) :
    (model A both).run (preset w) (patch z t m p) = (model A both).run (preset w) z ∧
      (model A both).final w (patch z t m p) = patch ((model A both).final w z) t m p := by
  induction w generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons e w ih =>
    have ih := ih fun j s hj => h j s (List.mem_cons_of_mem _ hj)
    have hr : (model A both).read e (patch z t m p) = (model A both).read e z := by
      rcases e with _ | ⟨j, s⟩
      · rfl
      · simp [model, patch, h j s List.mem_cons_self]
    have he : (model A both).effect e (patch z t m p) = patch ((model A both).effect e z) t m p := by
      rcases e with _ | ⟨j, s⟩
      · rfl
      · have := h j s List.mem_cons_self
        refine Prod.ext rfl (funext₂ fun i s' => ?_)
        simp only [model, patch]
        by_cases hi : i = j
        · subst hi; simp [this]
        · simp [hi]
    rw [Model.run_preset_cons, Model.run_preset_cons, Model.final_cons, Model.final_cons, hr, he, (ih _).1, (ih _).2]
    exact ⟨rfl, rfl⟩

private theorem follow_copy (j : ℕ) (i c : Bool) {t m : ℕ} (h₁ : t ≤ j) (h₂ : j < t + m) :
    follow (fun l s => if l = j ∧ s = i then c else s) t m i = c := by
  have copy : ∀ m t b, j < t → follow (fun l s => if l = j ∧ s = i then c else s) t m b = b := by
    intro m
    induction m with
    | zero => exact fun _ _ _ => rfl
    | succ m ih => intro t b ht; simp [follow, show t ≠ j by omega, ih (t + 1) b (by omega)]
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    by_cases ht : t = j
    · simp [follow, ht, copy]
    · simp only [follow, ht, false_and, if_false]
      exact ih (by omega) (by omega)

private theorem block {D : Pairs (State A)} {t m : ℕ} {z : Bool → State A}
    (hD : ∀ y u v, Rest (z y) t m y u v → D u v) (w : List (Option (ℕ × Bool))) :
    (∃ s x, (model A both).branchList D w s x x) ∨
      ∃ s z', ∀ u v, Rest z' t m false u v → (model A both).branchList D w s u v := by
  by_cases h : ∃ j s, some (j, s) ∈ w ∧ t ≤ j ∧ j < t + m
  · obtain ⟨j, s, hw, h₁, h₂⟩ := h
    obtain ⟨i, hi⟩ := spoil (A := A) (both := both) hw
    have hp (c : Bool) := follow_copy j (!i) c h₁ h₂
    have huv := hi (patch (z !i) t m fun l s => if l = j ∧ s = !i then true else s)
      (patch (z !i) t m fun l s => if l = j ∧ s = !i then false else s) rfl fun l t hl => by
        by_cases h : l = j
        · simp [patch, h, hl h]
        · simp [patch, h]
    have := Model.branchList_of_run _ (hD (!i) _ _ ⟨_, _, by rw [hp, hp]; decide, rfl, rfl⟩) w _ huv.1 rfl
    rw [huv.2] at this
    exact .inl ⟨_, _, this⟩
  · push Not at h
    have hr := run_patch (A := A) (both := both) fun j s hj hc => (h j s hj hc.1).not_gt hc.2
    refine .inr ⟨(model A both).run (preset w) (z false), (model A both).final w (z false), ?_⟩
    rintro u v ⟨p, q, hpq, rfl, rfl⟩
    rw [← (hr _ p).2, ← (hr _ q).2]
    exact Model.branchList_of_run _ (hD false _ _ ⟨p, q, hpq, rfl, rfl⟩) w _ (hr _ p).1 (hr _ q).1

private theorem not_within {n t : ℕ} {D : Pairs (State A)} {z : Bool → State A}
    (hD : ∀ y u v, Rest (z y) t (n + 1) y u v → D u v) : ¬ (model A both).within n D := by
  induction n generalizing t D z with
  | zero =>
    rintro ⟨w, hw⟩
    have hs : ∀ s u v, ¬ (model A both).branchList D w s u v := by
      have hseq : preset w = Tree.seq w fun _ : List (A ⊕ Bool) => .done () := by
        clear hw; induction w with
        | nil => rfl
        | cons e w ih => simp only [preset, Tree.seq, ih]
      rw [hseq, Model.seq_iff] at hw
      exact fun s u v h => hw s u v h rfl
    rcases block hD w with ⟨s, x, hx⟩ | ⟨s, z', hz⟩
    · exact hs _ _ _ hx
    · exact hs _ _ _ (hz _ _ ⟨fun _ _ => true, fun _ _ => false, by simp [follow], rfl, rfl⟩)
  | succ n ih =>
    rintro ⟨w, hw⟩
    rcases block hD w with ⟨s, x, hx⟩ | ⟨s, z', hz⟩
    · exact (Model.no_adaptive_iff _ _).2 ⟨_, Model.diagonal_trap _, x, hx⟩ (Model.within_adaptive _ (hw s))
    · refine ih (t := t + 1) (z := fun y => patch z' t 1 fun _ _ => y) ?_ (hw s)
      rintro y u v ⟨p, q, h, rfl, rfl⟩
      have hf (p : ℕ → Bool → Bool) :
          follow (fun i s => if i = t then y else p i s) t (n + 2) false = follow p (t + 1) (n + 1) y := by
        rw [follow, if_pos rfl]
        exact follow_congr (fun i hi _ => by simp [show i ≠ t by omega]) y
      have hz' (p : ℕ → Bool → Bool) : patch (patch z' t 1 fun _ _ => y) (t + 1) (n + 1) p =
          patch z' t (n + 2) fun i s => if i = t then y else p i s := by
        refine Prod.ext rfl (funext₂ fun i s => ?_)
        simp only [patch]
        split_ifs <;> first | rfl | omega
      exact hz _ _ ⟨_, _, by rwa [hf, hf], hz' p, hz' q⟩

private theorem not_within_target {len : A → ℕ} {first : A → Bool} {n : ℕ} (a : Bool → A)
    (hlen : ∀ y, len (a y) = n + 1) (hfirst : ∀ y, first (a y) = y) :
    ¬ (model A both).within n (disagreements (fun _ => True) (target len first)) := by
  refine not_within (t := 0) (z := fun y => (a y, fun _ _ => false)) ?_
  rintro y u v ⟨p, q, h, rfl, rfl⟩
  have ht (p : ℕ → Bool → Bool) : target len first (patch (a y, fun _ _ => false) 0 (n + 1) p) =
      follow p 0 (n + 1) y := by
    simp only [target, patch, hlen, hfirst]
    exact follow_congr (fun i _ hi => by funext s; simp [show i < n + 1 by omega]) y
  exact ⟨trivial, trivial, by rwa [ht, ht]⟩

theorem within_iff {k n : ℕ} :
    (model Bool both).within n (disagreements (fun _ => True) (target (fun _ => k) id)) ↔ k ≤ n := by
  refine ⟨fun h => ?_, fun h => Model.within_le _ h ?_⟩
  · by_contra hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact not_within_target id (fun _ => rfl) (fun _ => rfl) (Model.within_le _ (by omega : n ≤ m) h)
  · cases k with
    | zero =>
      refine Model.fixed_of_branch_empty _ none ?_
      rintro y u v ⟨x, x', ⟨-, -, h⟩, hx, hx', -⟩
      exact h (Sum.inl_injective (hx.trans hx'.symm))
    | succ k =>
      refine Model.within_succ_of_branch _ none fun y => ?_
      rcases y with a | y
      · exact within_opened (len := fun _ => k + 1) (first := id) a
      · exact Model.within_mono _ (by rintro u v ⟨x, x', h, hx, -⟩; cases hx) _ (Model.within_empty _ k)

theorem adaptive_and_not_within :
    let D := disagreements (fun _ => True) (target (A := ℕ × Bool) Prod.fst Prod.snd)
    (model (ℕ × Bool) both).adaptive D ∧ ∀ n, ¬ (model (ℕ × Bool) both).within n D := by
  refine ⟨?_, fun n => not_within_target (fun y => (n + 1, y)) (fun _ => rfl) fun _ => rfl⟩
  have h : ∀ y, (model (ℕ × Bool) both).adaptive ((model (ℕ × Bool) both).branch
      (disagreements (fun _ => True) (target Prod.fst Prod.snd)) none y) := fun y => by
    rcases y with a | y
    · exact Model.within_adaptive _ (within_opened (len := Prod.fst) (first := Prod.snd) a)
    · exact ⟨.done (), by rintro u v ⟨x, x', h, hx, -⟩; cases hx⟩
  choose k hk using h
  exact ⟨.ask none k, (Model.ask_iff _ _ _ _).2 hk⟩

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Chain
