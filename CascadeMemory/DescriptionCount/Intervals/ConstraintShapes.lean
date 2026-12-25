import CascadeMemory.DescriptionCount.Intervals.FlipConnectedSets
import CascadeMemory.Support.Relevance.GraftMixing

/-!
# Constraint shapes that keep a set of vectors flip-connected

A constraint shape is a Boolean relation; imposing it repeatedly on tuples of descriptions, repetitions allowed, cuts
out sets of vectors.  All of these are flip-connected if and only if, for one value `b`, every shape is `Settable b`
(`flipConnected_iff_settable`).  Graft-closed sets are those settable at both values (`mixClosed_iff_settable`).

Settability also places one endpoint of the count of a nonempty set: at `true` the greatest count is the number of
coordinates that can be `true` (`Settable.isGreatest`), at `false` the least is the number that must be
(`Settable.isLeast`).  The other endpoint need not be determined by the values each coordinate can take
(`endpoints_not_coordinatewise` in `RealizableSets.lean`).
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount.Intervals

open Relation Function
open _root_.Cascade.Support.Relevance (GraftClosed)

variable {ι κ : Type} [DecidableEq ι]

/-- In any member, a coordinate that takes the value `b` somewhere in `S` can be set to `b`: graft-closure
restricted to the value `b`. -/
def Settable (b : Bool) (S : Set (ι → Bool)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, ∀ i, u i = b → update v i b ∈ S

/-- The sets cut out by finitely many (at least one) constraints with shapes in `Γ`, each imposed on a tuple `σ` of
coordinates, possibly with repetitions. -/
inductive Imposed (Γ : Set (Σ m, Set (Fin m → Bool))) {ι : Type} : Set (ι → Bool) → Prop
  | one {r} (hr : r ∈ Γ) (σ : Fin r.1 → ι) : Imposed Γ {v | v ∘ σ ∈ r.2}
  | inter {S T} : Imposed Γ S → Imposed Γ T → Imposed Γ (S ∩ T)

omit [DecidableEq ι] in
theorem Imposed.comap {Γ : Set (Σ m, Set (Fin m → Bool))} {S : Set (ι → Bool)} (h : Imposed Γ S) (σ : ι → κ) :
    Imposed Γ {v : κ → Bool | v ∘ σ ∈ S} := by
  induction h with
  | one hr τ => exact .one hr (σ ∘ τ)
  | inter _ _ h1 h2 => exact .inter h1 h2

section Endpoints
variable [Fintype ι] {b : Bool} {S : Set (ι → Bool)}

private theorem Settable.reach (hS : Settable b S) {v : ι → Bool} (hv : v ∈ S) :
    ∃ m ∈ S, ReflTransGen (FlipAdj S) v m ∧ ReflTransGen (FlipAdj S) m v ∧ ∀ i, m i = b ↔ ∃ u ∈ S, u i = b := by
  classical
  suffices ∀ s : Finset ι, ∃ m ∈ S, ReflTransGen (FlipAdj S) v m ∧ ReflTransGen (FlipAdj S) m v ∧
      ∀ i ∈ s, (∃ u ∈ S, u i = b) → m i = b by
    obtain ⟨m, hm, h1, h2, h⟩ := this Finset.univ
    exact ⟨m, hm, h1, h2, fun i => ⟨fun e => ⟨m, hm, e⟩, h i (Finset.mem_univ i)⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, .refl, .refl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨m, hm, h1, h2, h⟩ := ih
    by_cases ha : ∃ u ∈ S, u a = b
    · obtain ⟨u, hu, e⟩ := ha
      have hm' := hS m hm u hu a e
      refine ⟨_, hm', h1.tail ⟨hm, hm', a, fun j hj => (update_of_ne hj _ _).symm⟩,
        .head ⟨hm', hm, a, fun j hj => update_of_ne hj _ _⟩ h2, fun i hi hu => ?_⟩
      by_cases hia : i = a
      · simp [hia]
      · rw [update_of_ne hia]; exact h i ((Finset.mem_insert.1 hi).resolve_left hia) hu
    · exact ⟨m, hm, h1, h2, fun i hi hu => (Finset.mem_insert.1 hi).elim (fun e => absurd (e ▸ hu) ha)
        fun hi => h i hi hu⟩

theorem Settable.flipConnected (hS : Settable b S) : FlipConnected S := fun v hv w hw => by
  obtain ⟨m, _, h1, -, hm⟩ := hS.reach hv
  obtain ⟨m', _, -, h2, hm'⟩ := hS.reach hw
  have : m = m' := funext fun i => by have := (hm i).trans (hm' i).symm; revert this; cases b <;> simp
  exact h1.trans (this ▸ h2)

open Classical in
theorem Settable.isGreatest (hS : Settable true S) (hne : S.Nonempty) :
    IsGreatest (wt '' S) (Finset.univ.filter fun i => ∃ v ∈ S, v i = true).card := by
  obtain ⟨m, hm, -, -, h⟩ := hS.reach hne.some_mem
  refine ⟨⟨m, hm, by simp [wt, h]⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.card_le_card fun i hi => by simp at hi ⊢; exact ⟨v, hv, hi⟩

open Classical in
theorem Settable.isLeast (hS : Settable false S) (hne : S.Nonempty) :
    IsLeast (wt '' S) (Finset.univ.filter fun i => ∀ v ∈ S, v i = true).card := by
  obtain ⟨m, hm, -, -, h⟩ := hS.reach hne.some_mem
  have h' : ∀ i, m i = true ↔ ∀ v ∈ S, v i = true := fun i => by
    have := not_congr (h i); simpa using this
  refine ⟨⟨m, hm, by simp [wt, h']⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.card_le_card fun i hi => by simp at hi ⊢; exact hi v hv

end Endpoints

theorem mixClosed_iff_settable (S : Set (ι → Bool)) : GraftClosed S ↔ ∀ b, Settable b S :=
  ⟨fun h _ v hv u hu i e => e ▸ h v hv u hu i, fun h v hv u hu i => h _ v hv u hu i rfl⟩

open Classical in
theorem image_wt_of_mixClosed [Fintype ι] {S : Set (ι → Bool)} (hS : GraftClosed S) (hne : S.Nonempty) :
    wt '' S = Set.Icc (Finset.univ.filter fun i => ∀ v ∈ S, v i = true).card
      (Finset.univ.filter fun i => ∃ v ∈ S, v i = true).card := by
  have h := (mixClosed_iff_settable S).1 hS
  exact Set.Subset.antisymm (fun _ hk => ⟨((h false).isLeast hne).2 hk, ((h true).isGreatest hne).2 hk⟩)
    ((count_image_ordConnected_of_flipConnected S (h true).flipConnected).out ((h false).isLeast hne).1
      ((h true).isGreatest hne).1)

private theorem Settable.of_shapes {Γ : Set (Σ m, Set (Fin m → Bool))} {b : Bool}
    (h : ∀ r ∈ Γ, Settable b r.2) {S : Set (ι → Bool)} (hS : Imposed Γ S) : Settable b S := by
  induction hS with
  | inter _ _ h1 h2 => exact fun v hv u hu i e => ⟨h1 v hv.1 u hu.1 i e, h2 v hv.2 u hu.2 i e⟩
  | @one r hr σ =>
    intro v hv u hu i e
    -- set the tuple's entries equal to `i` one at a time
    suffices ∀ s : Finset (Fin r.1), (fun k => if k ∈ s ∧ σ k = i then b else v (σ k)) ∈ r.2 by
      show update v i b ∘ σ ∈ r.2
      convert this Finset.univ using 1
      funext k; simp [update_apply]
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (show (fun k => v (σ k)) ∈ r.2 from hv)
    | insert a s _ ih =>
      by_cases ha : σ a = i
      · convert h r hr _ ih _ hu a (by simp [ha, e]) using 1
        funext k
        by_cases hk : k = a <;> simp [hk, ha]
      · convert ih using 2 with k
        by_cases hk : k = a <;> simp [hk, ha]

private theorem exists_exclusive {Γ : Set (Σ m, Set (Fin m → Bool))} (b : Bool)
    (hΓ : ∀ (ι : Type) [Finite ι] (S : Set (ι → Bool)), Imposed Γ S → FlipConnected S) :
    ∀ n, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Set (ι → Bool)), Fintype.card ι = n → Imposed Γ S →
      ¬ Settable b S → ∃ T : Set (Bool ⊕ Bool → Bool), Imposed Γ T ∧
        (∀ v ∈ T, ¬ (v (.inl false) = b ∧ v (.inl true) = b)) ∧
        Sum.elim (fun z => if z then !b else b) id ∈ T ∧ Sum.elim (fun z => if z then b else !b) id ∈ T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro ι _ _ S hn hS hb
  by_cases hm : ∃ i k : ι, ∃ h : i ≠ k, ¬ Settable b
      {w : {j // j ≠ k} → Bool | w ∘ (fun j => if hj : j = k then ⟨i, h⟩ else ⟨j, hj⟩) ∈ S}
  · obtain ⟨i, k, _, h⟩ := hm
    exact IH _ (hn ▸ Fintype.card_subtype_lt (x := k) (fun h => h rfl)) _ _ rfl (hS.comap _) h
  push Not at hm
  -- two coordinates that agree can be treated as one
  have merge : ∀ i k j, i ≠ k → j ≠ k → ∀ v ∈ S, v k = v i → ∀ u ∈ S, u k = u i → u j = b →
      (fun l => if l = j ∨ (j = i ∧ l = k) then b else v l) ∈ S := by
    intro i k j hik hjk v hv ev u hu eu e
    have key : ∀ x ∈ S, x k = x i →
        (fun j : {j // j ≠ k} => x j) ∘ (fun j => if hj : j = k then ⟨i, hik⟩ else ⟨j, hj⟩) ∈ S := by
      intro x hx ex
      convert hx using 1
      funext j; by_cases hj : j = k <;> simp [hj, ex]
    have := hm i k hik _ (key v hv ev) _ (key u hu eu) ⟨j, hjk⟩ e
    simp only [Set.mem_setOf_eq] at this
    convert this using 1
    funext l
    by_cases hl : l = k
    · subst hl; simp [update_apply, ev, hjk.symm, eq_comm]
    · simp [hl, update_apply]
  simp only [Settable, not_forall] at hb
  obtain ⟨p₀, hp₀, u, hu, i, hui, hpi⟩ := hb
  -- a step `p → q` inside `S` after which `i` can be set to `b`
  obtain ⟨p, q, ⟨hp, hq, k, hk⟩, hpi, hqi⟩ : ∃ p q, FlipAdj S p q ∧ update p i b ∉ S ∧ update q i b ∈ S := by
    by_contra hc
    push Not at hc
    refine ReflTransGen.head_induction_on (motive := fun v _ => update v i b ∈ S) (hΓ ι S hS _ hp₀ _ hu) ?_ ?_ |> hpi
    · rwa [← hui, update_eq_self]
    · intro v w hvw _ hw
      by_contra hv
      exact hc v w hvw hv hw
  have hpb : p i = !b := Bool.eq_not.2 fun h => hpi (by rwa [← h, update_eq_self])
  have hik : i ≠ k := by
    rintro rfl
    exact hpi (by convert hqi using 1; funext j; by_cases hj : j = i <;> simp [hj, hk])
  have hqb : q i = !b := (hk i hik).symm.trans hpb
  have hpq : p k = !q k := by
    by_contra h
    have : p = q := funext fun j => by by_cases hj : j = k; · simpa [hj] using h
                                       · exact hk j hj
    exact hpi (this ▸ hqi)
  have ne : ∀ {x y : Bool}, x = b → y = !b → x ≠ y := by rintro _ _ rfl rfl; simp
  rcases Bool.eq_or_eq_not (q k) b with hqk | hqk
  · -- `i` needs `k`: impose `S` and its mirror image under exchanging `i` and `k`
    exfalso
    rw [hqk] at hpq
    have hsw : ∀ v : ι → Bool, v i = v k → v ∘ Equiv.swap i k = v := fun v e => by
      funext j; simp only [comp, Equiv.swap_apply_def]; split_ifs <;> simp_all
    have hI := hΓ ι _ (hS.inter (hS.comap (Equiv.swap i k)))
    have hpI : p ∈ S ∩ {v | v ∘ Equiv.swap i k ∈ S} := ⟨hp, by
      rw [Set.mem_setOf_eq, hsw p (hpb.trans hpq.symm)]; exact hp⟩
    have hrI : update q i b ∈ S ∩ {v | v ∘ Equiv.swap i k ∈ S} := ⟨hqi, by
      rw [Set.mem_setOf_eq, hsw _ (by simp [hik.symm, hqk])]; exact hqi⟩
    by_cases hz : ∃ z, z ≠ i ∧ z ≠ k ∧ p z = !b
    · obtain ⟨z, hzi, hzk, hz⟩ := hz
      have star : ∀ v ∈ S, v z = v k → v i ≠ b := fun v hv e hvi => hpi (by
        convert merge k z i hzk.symm hzi.symm p hp (hz.trans hpq.symm) v hv e hvi using 1
        funext l; simp [update_apply, hik])
      suffices ∀ v, ReflTransGen (FlipAdj (S ∩ {v | v ∘ Equiv.swap i k ∈ S})) (update q i b) v →
          v i = b ∧ v k = b ∧ v z = !b from ne (this p (hI _ hrI _ hpI)).1 hpb rfl
      intro v hv
      induction hv with
      | refl => simp [hik.symm, hzi, hqk, ← hk z hzk, hz]
      | @tail v w _ h ih =>
        obtain ⟨-, ⟨hw, hw'⟩, l, hl⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih
        have s1 := star w hw
        have s2 := star _ hw'
        simp only [comp, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hzi hzk] at s2
        have e1 := hl i; have e2 := hl k; have e3 := hl z
        clear IH hm merge star hsw hΓ hI
        by_cases l1 : l = i
        · subst l1; have := e2 hik.symm; have := e3 hzi
          revert s1 s2; cases b <;> cases hh : w l <;> simp_all
        · by_cases l2 : l = k
          · subst l2; have := e1 hik; have := e3 hzk
            revert s1 s2; cases b <;> cases hh : w l <;> simp_all
          · have := e1 (Ne.symm l1); have := e2 (Ne.symm l2)
            revert s1 s2; cases b <;> cases hh : w z <;> simp_all
    · push Not at hz
      suffices ∀ v, ReflTransGen (FlipAdj (S ∩ {v | v ∘ Equiv.swap i k ∈ S})) p v → v = p by
        have := congrFun (this _ (hI _ hpI _ hrI)) i
        exact ne (by simp) hpb this
      intro v hv
      induction hv with
      | refl => rfl
      | @tail v w _ h ih =>
        subst ih
        obtain ⟨-, ⟨hw, hw'⟩, l, hl⟩ := h
        by_contra hne
        have hwl : w l = !v l := Bool.eq_not.2 fun e => hne (funext fun j => by
          by_cases hj : j = l
          · rw [hj, e]
          · exact (hl j hj).symm)
        refine hpi ?_
        by_cases l1 : l = i
        · convert hw using 1
          funext j; by_cases hj : j = i
          · subst hj; subst l1; simp [hwl, hpb]
          · simp [hj, hl j (l1 ▸ hj)]
        by_cases l2 : l = k
        · rw [Set.mem_setOf_eq] at hw'; convert hw' using 1
          funext j; simp only [comp, Equiv.swap_apply_def, update_apply]
          split_ifs with h1 h2
          · subst l2; simp [hwl, hpq]
          · rw [h2, ← hl i (Ne.symm l1), hpb, hpq]
          · exact hl j (l2 ▸ h2)
        · have hvl : v l = b := by simpa using hz l l1 l2
          have := merge i l i (Ne.symm l1) (Ne.symm l1) w hw (by rw [hwl, hvl, ← hl i (Ne.symm l1), hpb])
            _ hrI.1 (by simp [l1, ← hk l l2, hvl]) (by simp)
          convert this using 1
          funext j; by_cases hj : j = l
          · simp [hj, l1, hvl]
          · simp [hj, update_apply, hl j hj]
  · -- `i` and `k` exclude each other, throughout `S`
    rw [hqk, Bool.not_not] at hpq
    let σ : ι → Bool ⊕ Bool := fun j => if j = i then .inl false else if j = k then .inl true else .inr (p j)
    refine ⟨_, hS.comap σ, fun v hv ⟨h1, h2⟩ => hpi ?_, ?_, ?_⟩
    · convert merge i k i hik hik q hq (hqk.trans hqb.symm) _ hv (by simp [σ, hik.symm, h1, h2]) (by simp [σ, h1])
        using 1
      funext j; by_cases hj : j = k
      · simp [hj, hik.symm, hpq]
      · simp [hj, update_apply, hk j hj]
    · rw [Set.mem_setOf_eq]; convert hqi using 1
      funext j; by_cases hj : j = i
      · simp [σ, hj]
      · by_cases hj' : j = k
        · simp [σ, hj', hik.symm, hqk]
        · simp [σ, hj, hj', hk j hj']
    · rw [Set.mem_setOf_eq]; convert hp using 1
      funext j; by_cases hj : j = i
      · simp [σ, hj, hpb]
      · by_cases hj' : j = k
        · simp [σ, hj', hik.symm, hpq]
        · simp [σ, hj, hj']

theorem flipConnected_iff_settable (Γ : Set (Σ m, Set (Fin m → Bool))) :
    (∀ (ι : Type) [Finite ι] (S : Set (ι → Bool)), Imposed Γ S → FlipConnected S) ↔
      ∃ b, ∀ r ∈ Γ, Settable b r.2 := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have this (b : Bool) : ∃ T : Set (Bool ⊕ Bool → Bool), Imposed Γ T ∧
        (∀ v ∈ T, ¬ (v (.inl false) = b ∧ v (.inl true) = b)) ∧
        Sum.elim (fun z => if z then !b else b) id ∈ T ∧ Sum.elim (fun z => if z then b else !b) id ∈ T := by
      obtain ⟨r, hr, hb⟩ := hc b
      exact exists_exclusive b h _ _ r.2 rfl (Imposed.one hr id) hb
    obtain ⟨T, hT, hT', h1, h2⟩ := this true
    obtain ⟨U, hU, hU', h3, h4⟩ := this false
    suffices ∀ v, ReflTransGen (FlipAdj (T ∩ U)) (Sum.elim (fun z => if z then false else true) id) v →
        v (.inl false) = true ∧ v (.inl true) = false by
      simpa using this _ (h _ _ (hT.inter hU) _ ⟨h1, h4⟩ _ ⟨h2, h3⟩)
    intro v hv
    induction hv with
    | refl => simp
    | @tail v w _ hvw ih =>
      obtain ⟨-, ⟨hw, hw'⟩, i, hi⟩ := hvw
      have a := hT' w hw
      have b := hU' w hw'
      have e1 := hi (.inl false); have e2 := hi (.inl true)
      by_cases l1 : i = .inl false
      · have := e2 (by simp [l1]); revert a b; cases w (.inl false) <;> simp_all
      · have := e1 (Ne.symm l1); revert a b; cases w (.inl true) <;> simp_all
  · rintro ⟨b, hb⟩ ι _ S hS
    have := Fintype.ofFinite ι
    exact (Settable.of_shapes hb hS).flipConnected

end Cascade.DescriptionCount.Intervals
