import CascadeMemory.Withdrawal.LayeredPaths.BranchWitnesses
import CascadeMemory.Withdrawal.LayeredPaths.ChoiceBlockers

/-!
# Alternatives on the transitions and conditions at the values together

Each transition of a layered system is blocked by one of `we` alternative sets of reports, and each value carries a
monotone condition on the reports withdrawn, with at most `wv` minimal sets at the values between the ends.  If a path
that starts at `lo` and a path that ends at `ro` are open without any withdrawal and no path from `lo` to `ro` is, the
minimal withdrawals that open one number at most `∑ r < n, (n - r) * ((k - 2) * wv) ^ r * we ^ (r + 1)`, where `k`
bounds the number of values at a layer between the ends (`Layered.minimal_availBoth_encard_le`).  With one alternative
per transition the bound is that of `Layered.minimal_availWith_encard_le`, and with one minimal set per value that of
`minimal_availAmong_encard_le`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {n : ℕ} {ρ : Type}

/-- `W` opens some path from `lo` to `ro`: it contains one of the alternative blocker sets of each transition and meets
the condition of each value on the path. -/
def Layered.AvailBoth {w : ℕ} (S : Layered n ρ) (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin w → Finset ρ)
    (A : ∀ l, S.V l → Finset ρ → Prop) (W : Finset ρ) : Prop :=
  ∃ c, ∃ p : S.Path, (S.choose C c).Avl W p ∧ (∀ l, A l (p l) W) ∧ p 0 = S.lo ∧ p (Fin.last n) = S.ro

theorem Layered.minimal_availBoth_encard_le (S : Layered n ρ) {we wv k : ℕ}
    (C : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin we → Finset ρ) {A : ∀ l, S.V l → Finset ρ → Prop}
    (hA : ∀ l x, Monotone (A l x))
    (h1 : ∃ c, ∃ p : S.Path, (S.choose C c).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p 0 = S.lo)
    (h2 : ∃ c, ∃ p : S.Path, (S.choose C c).Avl ∅ p ∧ (∀ l, A l (p l) ∅) ∧ p (Fin.last n) = S.ro)
    (h3 : ¬ S.AvailBoth C A ∅) (hk : S.InternalCardLe k)
    (hw : ∀ l, l ≠ 0 → l ≠ Fin.last n → ∀ x, {W | Minimal (A l x) W}.encard ≤ wv) :
    {W | Minimal (S.AvailBoth C A) W}.encard ≤ ∑ r ∈ range n, (n - r) * ((k - 2) * wv) ^ r * we ^ (r + 1) := by
  classical
  let N (l) (x : S.V l) : Set (Finset ρ) := {W | Minimal (A l x) W ∧ (l = 0 ∨ l = Fin.last n → W = ∅)}
  have hN l x : (N l x).Finite := by
    by_cases h : l = 0 ∨ l = Fin.last n
    · exact (Set.finite_singleton ∅).subset fun W hW => hW.2 h
    · rw [not_or] at h
      exact (Set.finite_of_encard_le_coe (hw l h.1 h.2 x)).subset fun W hW => hW.1
  have := fun l x => (hN l x).to_subtype
  have hmin {l x} (h : A l x ∅) : Minimal (A l x) ∅ := ⟨h, fun _ _ _ => empty_subset _⟩
  have hemp {l x W} (h : A l x ∅) (hW : Minimal (A l x) W) : W = ∅ := subset_empty.1 (hW.2 h (empty_subset _))
  obtain ⟨c1, P, hP, hPA, hP0⟩ := h1
  obtain ⟨c2, Q, hQ, hQA, hQn⟩ := h2
  let S' : Layered n ρ :=
    { V := fun l => Σ x, N l x
      fin := fun l => Fintype.ofFinite _
      poss := fun i v v' => S.poss i v.1 v'.1
      B := fun _ _ _ => ∅
      lo := ⟨S.lo, ∅, hmin (hP0 ▸ hPA 0), fun _ => rfl⟩
      ro := ⟨S.ro, ∅, hmin (hQn ▸ hQA _), fun _ => rfl⟩ }
  let C' : ∀ i : Fin n, S'.V i.castSucc → S'.V i.succ → Fin we → Finset ρ := fun i v v' z => C i v.1 v'.1 z ∪ v'.2
  let P' : S'.Path := fun l => ⟨P l, ∅, hmin (hPA l), fun _ => rfl⟩
  let Q' : S'.Path := fun l => ⟨Q l, ∅, hmin (hQA l), fun _ => rfl⟩
  let lift (c : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin we) :
      ∀ i : Fin n, S'.V i.castSucc → S'.V i.succ → Fin we := fun i v v' => c i v.1 v'.1
  have hP' : (S'.choose C' (lift c1)).Avl ∅ P' := fun i => ⟨(hP i).1, by
    simpa [Layered.choose, C', lift, P'] using (hP i).2⟩
  have hQ' : (S'.choose C' (lift c2)).Avl ∅ Q' := fun i => ⟨(hQ i).1, by
    simpa [Layered.choose, C', lift, Q'] using (hQ i).2⟩
  have ext {l} {x y : S.V l} (h : x = y) (hx hy) : (⟨x, ∅, hx⟩ : S'.V l) = ⟨y, ∅, hy⟩ := by subst h; rfl
  have ext2 {l} {x y : S.V l} {W : Finset ρ} (h : x = y) (hW : W = ∅) (hx : W ∈ N l x) (hy : ∅ ∈ N l y) :
      (⟨x, W, hx⟩ : S'.V l) = ⟨y, ∅, hy⟩ := by subst h; subst hW; rfl
  have havail : S'.AvailAmong C' = S.AvailBoth C A := by
    ext W
    constructor
    · rintro ⟨c, p, hp, h0, hn⟩
      let d : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin we := fun i x y =>
        if x = (p i.castSucc).1 ∧ y = (p i.succ).1 then c i (p i.castSucc) (p i.succ) else c1 i x y
      refine ⟨d, fun l => (p l).1, fun i => ⟨(hp i).1, ?_⟩, fun l => ?_, congrArg Sigma.fst h0, congrArg Sigma.fst hn⟩
      · have : d i (p i.castSucc).1 (p i.succ).1 = c i (p i.castSucc) (p i.succ) := ite_eq_left ⟨rfl, rfl⟩
        show C i _ _ (d i _ _) ⊆ W
        rw [this]
        exact union_subset_left (hp i).2
      · refine hA l _ ?_ (p l).2.2.1.1
        induction l using Fin.cases with
        | zero => exact ((p 0).2.2.2 (.inl rfl)).le.trans (empty_subset _)
        | succ i => exact union_subset_right (hp i).2
    · rintro ⟨c, p, hp, hpA, h0, hn⟩
      choose m hm hmin' using fun l => exists_minimal_le_of_wellFoundedLT (A l (p l)) W (hpA l)
      have hv l (h : l = 0 ∨ l = Fin.last n) : m l = ∅ := by
        refine hemp ?_ (hmin' l)
        rcases h with rfl | rfl
        · exact h0 ▸ hP0 ▸ hPA 0
        · exact hn ▸ hQn ▸ hQA _
      refine ⟨lift c, fun l => ⟨p l, m l, hmin' l, hv l⟩, fun i => ⟨(hp i).1, union_subset (hp i).2 (hm _)⟩, ?_, ?_⟩
      · exact ext2 h0 (hv 0 (.inl rfl)) _ _
      · exact ext2 hn (hv _ (.inr rfl)) _ _
  have hcard : S'.InternalCardLe ((k - 2) * wv + 2) := by
    intro l h0 hn
    have hne : P l ≠ Q l := fun h => by
      -- the two free paths cannot meet, else they splice into a path available under `∅`
      refine h3 ?_
      let p : S.Path := fun m => if m ≤ l then P m else Q m
      let d : ∀ i : Fin n, S.V i.castSucc → S.V i.succ → Fin we := fun i x y =>
        if i.castSucc < l then c1 i x y else c2 i x y
      have low : ∀ m, m ≤ l → p m = P m := fun m hm => ite_eq_left hm
      have high : ∀ m, l ≤ m → p m = Q m := fun m hm => by
        rcases hm.lt_or_eq with hlt | rfl
        · exact ite_eq_right (not_le.2 hlt)
        · exact (low _ le_rfl).trans h
      refine ⟨d, p, fun i => ?_, fun m => ?_, (low 0 (Fin.zero_le _)).trans hP0, (high _ (Fin.le_last _)).trans hQn⟩
      · by_cases hi : i.castSucc < l
        · have e1 := low _ hi.le
          have e2 := low _ (Fin.castSucc_lt_iff_succ_le.1 hi)
          have e3 : d i = c1 i := funext fun x => funext fun y => ite_eq_left hi
          have := hP i
          simp only [Layered.choose] at this ⊢
          rw [e1, e2, e3]; exact this
        · have e1 := high _ (not_lt.1 hi)
          have e2 := high _ ((not_lt.1 hi).trans Fin.castSucc_lt_succ.le)
          have e3 : d i = c2 i := funext fun x => funext fun y => ite_eq_right hi
          have := hQ i
          simp only [Layered.choose] at this ⊢
          rw [e1, e2, e3]; exact this
      · rcases le_total m l with hm | hm
        · rw [low m hm]; exact hPA m
        · rw [high m hm]; exact hQA m
    have one {x} (hx : A l x ∅) : Nat.card (N l x) ≤ 1 := by
      have : Subsingleton (N l x) := ⟨fun a b => Subtype.ext ((hemp hx a.2.1).trans (hemp hx b.2.1).symm)⟩
      exact Finite.card_le_one_iff_subsingleton.2 this
    have le x : Nat.card (N l x) ≤ wv := by
      have h := (Set.encard_le_encard (show N l x ⊆ _ from fun W hW => hW.1)).trans (hw l h0 hn x)
      rw [← (hN l x).cast_ncard_eq] at h
      exact_mod_cast h
    have : Nat.card (S'.V l) = ∑ x, Nat.card (N l x) := Nat.card_sigma
    rw [Fintype.card_eq_nat_card, this, ← add_sum_erase _ _ (mem_univ (P l)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ (Q l)⟩)]
    have hc := sum_le_card_nsmul ((univ.erase (P l)).erase (Q l)) (fun x => Nat.card (N l x)) wv fun x _ => le x
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
      smul_eq_mul] at hc
    have hk' := Nat.mul_le_mul_right wv (Nat.sub_le_sub_right (hk l h0 hn) 2)
    have := one (hPA l)
    have := one (hQA l)
    rw [Nat.sub_sub, one_add_one_eq_two] at hc
    omega
  have := S'.minimal_availAmong_encard_le C' ⟨lift c1, P', hP', ext hP0 _ _⟩ ⟨lift c2, Q', hQ', ext hQn _ _⟩
    (by rwa [havail]) hcard
  rwa [havail, Nat.add_sub_cancel] at this

end Cascade.Withdrawal.LayeredPaths
