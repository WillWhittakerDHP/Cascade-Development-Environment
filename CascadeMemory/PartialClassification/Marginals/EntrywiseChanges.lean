import CascadeMemory.Form.Splits.Closure.Basic
import CascadeMemory.Form.Splits.FiniteChanges
import CascadeMemory.PartialClassification.Marginals.Basic
import CascadeMemory.Support.Relevance.GraftMixing
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Which changes keep an entrywise record sufficient

An entrywise record gives each entry a set of allowed values, and its completions are the product of those sets.  With
finitely many entries, old and new:
* a constraint `A` meets every such product in a product or the empty set iff `A` is itself a product or empty
  (`mixClosed_iff_pi`, `mixClosed_pi`, `MixClosed.inter`);
* a revision or change of classification given by a map of completions takes every product to a product or the empty
  set iff no change of a single old entry can change two new ones, together or separately
  (`forall_mixClosed_image_pi_iff`);
* a change given by a relation does so iff each mix of two of its results comes from a mix of their sources
  (`forall_mixClosed_relImage_pi_iff`), and there one old entry can affect two new ones
  (`exists_relImage_pi_mixClosed`);
* when entries or finer values are added, a question that reads only the old entries, of which there is at least one,
  has its determined negatives carried by separate statuses iff it had before (`marginalAdequate_comp_iff`).

With infinitely many entries a mix-closed set need not be a product, a question with mix-closed negatives need not be
marginally adequate (`mixClosed_finiteSupport`), and a set closed under grafting need not be mix-closed
(`exists_graftClosed_not_mixClosed`).
-/

set_option autoImplicit false

namespace Cascade.PartialClassification.Marginals

open Set Function
open Support.Relevance (Flip)

variable {ι κ α β : Type*}

theorem mixClosed_iff_graftClosed [Finite ι] [DecidableEq ι] {S : Set (ι → α)} :
    MixClosed S ↔ Support.Relevance.GraftClosed S := by
  classical
  have := Fintype.ofFinite ι
  rw [Support.Relevance.graftClosed_iff_piecewise]
  refine ⟨fun h x hx y hy s => h x y _ hx hy fun i => ?_, fun h x y z hx hy hz => ?_⟩
  · by_cases hi : i ∈ s <;> simp [hi]
  · convert h x hx y hy (Finset.univ.filter fun i => z i = y i) using 1
    funext i
    by_cases hi : z i = y i
    · simp [hi]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hi)]
      exact (hz i).resolve_right hi

theorem exists_graftClosed_not_mixClosed :
    ∃ S : Set (ℕ → Bool), Support.Relevance.GraftClosed S ∧ ¬ MixClosed S := by
  -- the eventually constant sequences
  refine ⟨{x | ∃ b, {i | x i ≠ b}.Finite}, ?_, fun h => ?_⟩
  · rintro x ⟨b, hb⟩ y - i
    refine ⟨b, (hb.union (finite_singleton i)).subset fun j hj => ?_⟩
    by_cases hji : j = i
    · exact Or.inr hji
    · exact Or.inl (by simpa [update_of_ne hji] using hj)
  · obtain ⟨b, hb⟩ := h (fun _ => true) (fun _ => false) (fun i => decide (i % 2 = 0)) ⟨true, by simp⟩ ⟨false, by simp⟩
      (fun i => by by_cases hi : i % 2 = 0 <;> simp [hi])
    refine infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + if b then 1 else 0) (fun m n hmn => ?_)
      (fun n => ?_) hb
    · simpa using hmn
    · cases b <;> simp [Nat.add_mod]

theorem MixClosed.preimage {S : Set (ι → α)} (hS : MixClosed S) {φ : (κ → β) → ι → α}
    (hφ : ∀ i, ∃ k, ∀ x y, x k = y k → φ x i = φ y i) : MixClosed (φ ⁻¹' S) := by
  refine fun x y z hx hy hz => hS _ _ _ hx hy fun i => ?_
  obtain ⟨k, hk⟩ := hφ i
  exact (hz k).imp (hk z x) (hk z y)

theorem mixClosed_preimage_iff {σ : ι → κ} (hσ : Injective σ) {f : ι → β → α} (hf : ∀ i, Surjective (f i))
    (S : Set (ι → α)) : MixClosed ((fun (x : κ → β) i => f i (x (σ i))) ⁻¹' S) ↔ MixClosed S := by
  classical
  refine ⟨fun h x y z hx hy hz => ?_, fun h => h.preimage fun i => ⟨σ i, fun x y e => congrArg (f i) e⟩⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim x z ▸ hx
  have ext (w : ι → α) : ∃ w' : κ → β, (∀ i, w' (σ i) = surjInv (hf i) (w i)) ∧
      ∀ k ∉ range σ, w' k = surjInv (hf i₀) (x i₀) :=
    ⟨extend σ (fun i => surjInv (hf i) (w i)) fun _ => surjInv (hf i₀) (x i₀),
      fun i => hσ.extend_apply _ _ i, fun k hk => extend_apply' _ _ k hk⟩
  have back {w : ι → α} {w' : κ → β} (e : ∀ i, w' (σ i) = surjInv (hf i) (w i)) :
      (fun i => f i (w' (σ i))) = w :=
    funext fun i => (congrArg (f i) (e i)).trans (surjInv_eq (hf i) _)
  obtain ⟨x', hx', ox⟩ := ext x
  obtain ⟨y', hy', oy⟩ := ext y
  obtain ⟨z', hz', oz⟩ := ext z
  have := h x' y' z' (by simpa [back hx'] using hx) (by simpa [back hy'] using hy) fun k => by
    by_cases hk : k ∈ range σ
    · obtain ⟨i, rfl⟩ := hk
      rw [hx', hy', hz']
      exact (hz i).imp (congrArg _) (congrArg _)
    · exact .inl ((oz k hk).trans (ox k hk).symm)
  simpa [back hz'] using this

theorem marginalAdequate_comp_iff [Finite κ] [Nonempty ι] {σ : ι → κ} (hσ : Injective σ) {f : ι → β → α}
    (hf : ∀ i, Surjective (f i)) (q : (ι → α) → Prop) :
    MarginalAdequate (fun x : κ → β => q fun i => f i (x (σ i))) ↔ MarginalAdequate q := by
  classical
  have := Finite.of_injective σ hσ
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have : Nonempty κ := .map σ ‹_›
  rw [marginalAdequate_iff_mixClosed, marginalAdequate_iff_mixClosed]
  exact mixClosed_preimage_iff hσ hf {x | ¬ q x}

theorem forall_mixClosed_relImage_pi_iff (r : (ι → α) → (κ → β) → Prop) :
    (∀ T, MixClosed {v | ∃ x ∈ pi univ T, r x v}) ↔
      ∀ x y u v z, r x u → r y v → (∀ k, z k = u k ∨ z k = v k) → ∃ w, (∀ i, w i = x i ∨ w i = y i) ∧ r w z := by
  refine ⟨fun h x y u v z hu hv hz => ?_, ?_⟩
  · obtain ⟨w, hw, hr⟩ := h (fun i => {x i, y i}) u v z ⟨x, fun _ _ => .inl rfl, hu⟩ ⟨y, fun _ _ => .inr rfl, hv⟩ hz
    exact ⟨w, fun i => hw i trivial, hr⟩
  · rintro h T u v z ⟨x, hx, hu⟩ ⟨y, hy, hv⟩ hz
    obtain ⟨w, hw, hr⟩ := h x y u v z hu hv hz
    exact ⟨w, mixClosed_pi T x y w hx hy hw, hr⟩

theorem exists_relImage_pi_mixClosed : ∃ r : (Unit → Bool) → (Fin 2 → Bool) → Prop,
    (∀ T, MixClosed {v | ∃ x ∈ pi univ T, r x v}) ∧
      ∀ k, marg {v | r (fun _ => false) v} k ≠ marg {v | r (fun _ => true) v} k := by
  refine ⟨fun x v => x () = false → v = fun _ => false, (forall_mixClosed_relImage_pi_iff _).2 ?_, fun k h => ?_⟩
  · intro x y u v z hu hv hz
    cases hx : x ()
    · cases hy : y ()
      · exact ⟨x, fun _ => .inl rfl, fun _ => funext fun k => by simpa [hu hx, hv hy] using hz k⟩
      · exact ⟨y, fun _ => .inr rfl, by simp [hy]⟩
    · exact ⟨x, fun _ => .inl rfl, by simp [hx]⟩
  · have : true ∈ marg {v : Fin 2 → Bool | true = false → v = fun _ => false} k := ⟨fun _ => true, by simp, rfl⟩
    rw [← h] at this
    simp [marg] at this

section Finite
variable {ι κ α β : Type} [Finite ι]

private theorem eq_of_steps [DecidableEq ι] {γ : Type*} (g : (ι → α) → γ) (u v : ι → α)
    (h : ∀ w t, (∀ j, w j = u j ∨ w j = v j) → g (update w t (v t)) = g w) : g v = g u :=
  (Form.Splits.ProfileTrees.rel_of_update Eq (fun _ => rfl) (fun _ _ _ => Eq.trans) (toFinite _) fun s t _ =>
    (h _ t fun j => by by_cases hj : j ∈ s <;> simp [hj]).symm).symm

private theorem not_two [DecidableEq ι] [DecidableEq κ] {f : (ι → α) → κ → β}
    (hf : ∀ T, MixClosed (f '' pi univ T)) (n : ℕ) :
    ∀ (i : ι) (k l : κ) (x x' y y' : ι → α), k ≠ l → (∀ j ≠ i, x j = x' j) → (∀ j ≠ i, y j = y' j) →
      {j | j ≠ i ∧ x j ≠ y j}.ncard = n → f x k ≠ f x' k → f y l = f y' l := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro i k l x x' y y' hkl hx hy hn hk
  by_contra hl
  -- Induction on `n`, the number of entries other than `i` at which the two influences of `i` are witnessed
  -- differently.
  -- Away from entry `j`, where the witnesses differ, `f · l` is constant on the box they span.
  have const {k l : κ} {x x' y y' : ι → α} (hkl : k ≠ l) (hx : ∀ j ≠ i, x j = x' j) (hy : ∀ j ≠ i, y j = y' j)
      (hn : {j | j ≠ i ∧ x j ≠ y j}.ncard = n) (hk : f x k ≠ f x' k) (hl : f y l ≠ f y' l) {j : ι} (hj : j ≠ i)
      (hxy : x j ≠ y j) (z : ι → α) (hz : ∀ t ≠ i, z t = x t ∨ z t = y t) (hzj : z j = x j) : f z l = f x l := by
    set D := {j | j ≠ i ∧ x j ≠ y j}
    have small {A : Set ι} {s : ι} (h : A ⊆ D) (hs : s ∈ D) (h' : s ∉ A) : A.ncard < n :=
      hn ▸ ncard_lt_ncard ⟨h, fun h => h' (h hs)⟩
    refine eq_of_steps (f · l) x z fun w t hw => ?_
    have hwj : w j = x j := (hw j).elim id (·.trans hzj)
    have hwD {s} (hs : s ≠ i) (e : x s ≠ w s) : s ∈ D :=
      ⟨hs, fun e' => e (((hw s).elim id fun h => h.trans ((hz s hs).elim id (·.trans e'.symm))).symm)⟩
    by_cases ht : t = i
    · subst ht
      refine (ih _ (small ?_ ⟨hj, hxy⟩ ?_) t k l x x' w _ hkl hx (fun s hs => by simp [hs]) rfl hk).symm
      exacts [fun s hs => hwD hs.1 hs.2, by simp [hwj]]
    by_cases hwt : z t = w t
    · rw [hwt, update_eq_self]
    have hwx : w t = x t := (hw t).resolve_right (hwt ·.symm)
    have hzy : z t = y t := (hz t ht).resolve_left (hwt <| ·.trans hwx.symm)
    have htD : t ∈ D := ⟨ht, fun e => hwt (hzy.trans (e.symm.trans hwx.symm))⟩
    -- `t` influences `k` at `x` or at `x'`, since after changing `t` the entry `i` no longer does.
    have flat : f (update x t (y t)) k = f (update x' t (y t)) k := by
      by_contra hne
      refine hl (ih _ (small ?_ htD ?_) i k l _ _ y y' hkl (fun s hs => ?_) hy rfl hne)
      · exact fun s hs => ⟨hs.1, fun e => hs.2 (by by_cases h : s = t <;> simp_all)⟩
      · simp
      · by_cases h : s = t
        · simp [h]
        · simpa [h] using hx s hs
    have near {p : ι → α} (hp : ∀ s ≠ i, x s = p s) (hne : f p k ≠ f (update p t (y t)) k) :
        f (update w t (z t)) l = f w l := by
      have sub : {s | s ≠ t ∧ p s ≠ w s} ⊆ insert i ((D \ {j}) \ {t}) := fun s hs => by
        by_cases h : s = i
        · exact .inl h
        · exact .inr ⟨⟨hwD h (hp s h ▸ hs.2), by rintro rfl; exact hs.2 ((hp _ h).symm.trans hwj.symm)⟩, hs.1⟩
      have htj : t ≠ j := by rintro rfl; exact hwt (hzj.trans hwj.symm)
      have := ncard_le_ncard sub
      have := ncard_insert_le i ((D \ {j}) \ {t})
      have := ncard_diff_singleton_lt_of_mem (s := D \ {j}) ⟨htD, htj⟩
      have := ncard_diff_singleton_lt_of_mem (s := D) ⟨hj, hxy⟩
      exact (ih _ (by omega) t k l p _ w _ hkl (fun s hs => by simp [hs]) (fun s hs => by simp [hs]) rfl hne).symm
    by_cases h : f x k = f (update x t (y t)) k
    · exact near hx fun h' => hk (h.trans (flat.trans h'.symm))
    · exact near (fun _ _ => rfl) h
  have mix {T : ι → Set α} {p q : ι → α} (hp : p ∈ pi univ T) (hq : q ∈ pi univ T) :
      ∃ w ∈ pi univ T, f w k = f p k ∧ f w l = f q l := by
    obtain ⟨w, hw, e⟩ := hf T _ _ (update (f p) l (f q l)) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ fun s => by
      by_cases h : s = l <;> simp [h]
    exact ⟨w, hw, by simp [e, hkl], by simp [e]⟩
  obtain ⟨q, hq, hql⟩ : ∃ q, (∀ s ≠ i, y s = q s) ∧ f q l ≠ f x l := by
    by_cases h : f y l = f x l
    exacts [⟨y', hy, fun h' => hl (h.trans h'.symm)⟩, ⟨y, fun _ _ => rfl, h⟩]
  by_cases hD : ∃ j, j ≠ i ∧ x j ≠ y j
  · obtain ⟨j, hj, hxy⟩ := hD
    obtain ⟨p, hp, hpk⟩ : ∃ p, (∀ s ≠ i, x s = p s) ∧ f p k ≠ f y k := by
      by_cases h : f x k = f y k
      exacts [⟨x', hx, fun h' => hk (h.trans h'.symm)⟩, ⟨x, fun _ _ => rfl, h⟩]
    obtain ⟨w, hw, hwk, hwl⟩ := mix (T := fun s => {a | s ≠ i → a = x s ∨ a = y s}) (p := p) (q := q)
      (fun s _ hs => .inl (hp s hs).symm) (fun s _ hs => .inr (hq s hs).symm)
    rcases hw j trivial hj with e | e
    · exact hql (hwl ▸ const hkl hx hy hn hk hl hj hxy w (fun s hs => hw s trivial hs) e)
    · refine hpk (hwk ▸ const hkl.symm hy hx ?_ hl hk hj hxy.symm w (fun s hs => (hw s trivial hs).symm) e)
      simpa only [ne_comm (a := y _)] using hn
  · push Not at hD
    have two {u v : ι → α} (hu : ∀ s ≠ i, u s = v s) : f u k = f v k ∨ f u l = f v l := by
      obtain ⟨w, hw, hwk, hwl⟩ := mix (T := fun s => {u s, v s}) (p := u) (q := v) (by simp [pi]) (by simp [pi])
      rcases hw i trivial with e | e
      · have : w = u := funext fun s => (hw s trivial).elim id fun h => by
          by_cases hs : s = i
          exacts [hs ▸ e, h.trans (hu s hs).symm]
        exact .inr (this ▸ hwl)
      · have : w = v := funext fun s => (hw s trivial).elim (fun h => by
          by_cases hs : s = i
          exacts [hs ▸ e, h.trans (hu s hs)]) id
        exact .inl (this ▸ hwk).symm
    have hxq (s) (hs : s ≠ i) : x s = q s := (hD s hs).trans (hq s hs)
    have hxl := (two hx).resolve_left hk
    exact hk (((two hxq).resolve_right hql.symm).trans
      ((two fun s hs => (hx s hs).symm.trans (hxq s hs)).resolve_right fun h => hql (h.symm.trans hxl.symm)).symm)

theorem forall_mixClosed_image_pi_iff (f : (ι → α) → κ → β) :
    (∀ T, MixClosed (f '' pi univ T)) ↔ ∀ i k l, Flip univ (f · k) i → Flip univ (f · l) i → k = l := by
  classical
  refine ⟨fun hf i k l ⟨x, _, x', _, hx, hk⟩ ⟨y, _, y', _, hy, hl⟩ => by_contra fun hkl =>
    hl (not_two hf _ i k l x x' y y' hkl hx hy rfl hk), ?_⟩
  rintro h T _ _ z ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hz
  let w i := if ∃ k, Flip univ (f · k) i ∧ z k ≠ f x k then y i else x i
  refine ⟨w, fun i _ => ?_, funext fun k => ?_⟩
  · by_cases hi : ∃ k, Flip univ (f · k) i ∧ z k ≠ f x k <;> simp only [w, hi, if_true, if_false]
    exacts [hy i trivial, hx i trivial]
  have step {u v : ι → α} (e : ∀ i, Flip univ (f · k) i → v i = u i) : f v k = f u k :=
    eq_of_steps (f · k) u v fun s t hs => by
      by_contra hne
      have := e t ⟨_, trivial, s, trivial, fun j hj => update_of_ne hj _ _, hne⟩
      exact hne (by rw [show v t = s t from (hs t).elim (this.trans ·.symm) Eq.symm, update_eq_self])
  by_cases hk : z k = f x k
  · refine (step fun i hi => if_neg ?_).trans hk.symm
    rintro ⟨l, hl, hne⟩
    exact hne (h i k l hi hl ▸ hk)
  · exact (step fun i hi => if_pos ⟨k, hi, hk⟩).trans ((hz k).resolve_left hk).symm

end Finite

open Form.Splits.Examples.FiniteSupport (C)

theorem mixClosed_finiteSupport :
    MixClosed C ∧ ¬ (C = ∅ ∨ ∃ T, C = pi univ T) ∧ ¬ MarginalAdequate (· ∉ C) := by
  have h₀ : (fun _ => false) ∈ C := by simp [C]
  have h₁ : (fun _ => true) ∉ C := by simp [C, infinite_univ]
  have single (i : ℕ) : update (fun _ => false) i true ∈ C :=
    (finite_singleton i).subset fun j hj => by by_contra h; simp_all [update_of_ne h]
  refine ⟨fun x y z hx hy hz => (hx.union hy).subset fun i hi => ?_, ?_, fun h => ?_⟩
  · exact (hz i).imp (·.symm.trans hi) (·.symm.trans hi)
  · rintro (h | ⟨T, h⟩)
    · exact (h ▸ h₀ : _ ∈ (∅ : Set (ℕ → Bool)))
    · refine h₁ (h ▸ fun i _ => ?_)
      have := (h ▸ single i : _ ∈ pi univ T) i trivial
      rwa [update_self] at this
  · refine ((h C univ fun i => ?_).1 ⟨⟨_, h₀⟩, fun x hx h => h hx⟩).2 _ trivial h₁
    refine Subset.antisymm (image_mono (subset_univ _)) fun b _ => ?_
    cases b
    exacts [⟨_, h₀, rfl⟩, ⟨_, single i, update_self ..⟩]

end Cascade.PartialClassification.Marginals
