import CascadeMemory.Choice.Transversal.Compactness
import CascadeMemory.Settling.Obstructions.DecisionComplexity

/-!
# How many tests a fixed choice needs

For a downward-closed issue, a finite cover of the family by certificate cells bounds the size of some sufficient choice
(`exists_sufficient_card_le_of_cover`), and so does a strategy: if the family is settleable within `n` readings and each
test has at most `k` outcomes on it, some sufficient choice has at most `1 + k + ⋯ + k ^ (n - 1)` tests
(`exists_sufficient_card_le_of_settleable`).  This is attained for every `n` and every `k ≥ 2` (`FollowPath`).  With
more outcomes there is no bound: in `NamedBit` two readings settle what no fixed choice settles without one test for
each outcome of the first, hence no finite choice if these are infinitely many.  A further case that accepts every
response and reads like an existing one changes neither which choices are sufficient nor how many readings settle the
family (`sufficient_insert_iff`, `settleable_insert_iff`).

In `SomeTrue` a strategy needs as many readings in the worst case as there are tests (`card_le_of_settleable`), and
reading until the first `true` takes fewer than two readings on average over all cases (`exists_settles_sum_lt`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

theorem exists_sufficient_card_le_of_cover {I : Issue X} (hI : IsLowerSet I) {t : ι → X → O} {J : Set ι} {Γ : Set X}
    (P : Finset X) (F : X → Finset ι) (hF : ∀ p ∈ P, ↑(F p) ⊆ J ∧ jointCell t (F p) Γ p ∈ I)
    (hP : ∀ x ∈ Γ, ∃ p ∈ P, x ∈ jointCell t (F p) Γ p) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ K.card ≤ ∑ p ∈ P, (F p).card ∧ Sufficient I t K Γ := by
  classical
  refine ⟨P.biUnion F, by simpa using fun p hp => (hF p hp).1, Finset.card_biUnion_le, fun x hx => ?_⟩
  obtain ⟨p, hp, h⟩ := hP x hx
  exact hI (a := jointCell t (F p) Γ p) (fun y hy => ⟨hy.1, fun i hi =>
    (hy.2 i (Finset.mem_biUnion.2 ⟨p, hp, hi⟩)).trans (h.2 i hi)⟩) (hF p hp).2

theorem exists_sufficient_card_le_of_settleable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {k n : ℕ} {Γ : Set X}
    (hk : ∀ i ∈ A, (t i '' Γ).encard ≤ k) (h : Settleable R t A n Γ) :
    ∃ K : Finset ι, ↑K ⊆ A ∧ K.card ≤ ∑ j ∈ Finset.range n, k ^ j ∧ Sufficient (mentionSome R) t K Γ := by
  classical
  have h0 : Γ ∈ mentionSome R → ∀ m, ∃ K : Finset ι, ↑K ⊆ A ∧ K.card ≤ m ∧ Sufficient (mentionSome R) t K Γ :=
    fun h m => ⟨∅, by simp, by simp, fun x _ => mentionSome_down R _ _ (jointCell_subset x) h⟩
  induction n generalizing Γ with
  | zero => exact h0 ((settleable_zero_iff ..).1 h) _
  | succ n ih =>
    obtain h | ⟨i, hi, h⟩ := (settleable_succ_iff ..).1 h
    · exact h0 h _
    have hsub (o : O) : cell t Γ i o ⊆ Γ := Set.sep_subset ..
    choose K hKA hK hs using fun o => ih (fun j hj => (Set.encard_le_encard (Set.image_mono (hsub o))).trans (hk j hj))
      (h o) fun h m => ⟨∅, by simp, by simp, fun x _ => mentionSome_down R _ _ (jointCell_subset x) h⟩
    have hfin := Set.finite_of_encard_le_coe (hk i hi)
    refine ⟨insert i (hfin.toFinset.biUnion K), ?_, ?_, fun x hx => ?_⟩
    · simpa [Set.insert_subset_iff, hi] using fun x _ => hKA (t i x)
    · refine (Finset.card_insert_le _ _).trans ?_
      rw [geom_sum_succ]
      have : hfin.toFinset.card ≤ k := by exact_mod_cast hfin.encard_eq_coe_toFinset_card ▸ hk i hi
      exact Nat.succ_le_succ
        ((Finset.card_biUnion_le_card_mul _ _ _ fun o _ => hK o).trans (Nat.mul_le_mul_right _ this))
    · refine mentionSome_down R _ _ (fun y hy => ?_) (hs (t i x) x ⟨hx, rfl⟩)
      refine ⟨⟨hy.1, hy.2 i (by simp)⟩, fun j hj => hy.2 j ?_⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t i x, by simpa using ⟨x, hx, rfl⟩, hj⟩)

theorem mentionSome_insert_iff {R : X → Y → Prop} {z : X} (hz : ∀ y, R z y) {S : Set X} :
    insert z S ∈ mentionSome R ↔ S ∈ mentionSome R :=
  exists_congr fun y => ⟨fun h x hx => h x (.inr hx), by rintro h x (rfl | hx); exacts [hz y, h x hx]⟩

theorem sufficient_insert_iff {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {Γ : Set X} {x z : X}
    (hz : ∀ y, R z y) (hx : x ∈ Γ) (hzx : ∀ i ∈ J, t i z = t i x) :
    Sufficient (mentionSome R) t J (insert z Γ) ↔ Sufficient (mentionSome R) t J Γ := by
  have key (w : X) : jointCell t J (insert z Γ) w ∈ mentionSome R ↔ jointCell t J Γ w ∈ mentionSome R := by
    have h1 : jointCell t J Γ w ⊆ jointCell t J (insert z Γ) w := fun y hy => ⟨.inr hy.1, hy.2⟩
    have h2 : jointCell t J (insert z Γ) w ⊆ insert z (jointCell t J Γ w) := by
      rintro y ⟨rfl | hy, e⟩
      exacts [.inl rfl, .inr ⟨hy, e⟩]
    exact ⟨mentionSome_down R _ _ h1, fun h => mentionSome_down R _ _ h2 ((mentionSome_insert_iff hz).2 h)⟩
  refine ⟨fun h w hw => (key w).1 (h w (.inr hw)), ?_⟩
  rintro h w (rfl | hw)
  · have h1 : jointCell t J Γ w ⊆ jointCell t J Γ x := fun y hy =>
      ⟨hy.1, fun i hi => (hy.2 i hi).trans (hzx i hi)⟩
    exact (key _).2 (mentionSome_down R _ _ h1 (h x hx))
  · exact (key w).2 (h w hw)

theorem settleable_insert_iff {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {x z : X}
    (hz : ∀ y, R z y) (hx : x ∈ Γ) (hzx : ∀ i ∈ A, t i z = t i x) :
    Settleable R t A n (insert z Γ) ↔ Settleable R t A n Γ := by
  refine ⟨settleable_mono _ _ subset_rfl le_rfl (Set.subset_insert ..), fun h => ?_⟩
  induction n generalizing Γ with
  | zero => exact (settleable_zero_iff ..).2 ((mentionSome_insert_iff hz).2 ((settleable_zero_iff ..).1 h))
  | succ n ih =>
    refine (settleable_succ_iff ..).2 (((settleable_succ_iff ..).1 h).imp (mentionSome_insert_iff hz).2 ?_)
    rintro ⟨i, hi, h⟩
    refine ⟨i, hi, fun o => ?_⟩
    by_cases e : t i z = o
    · refine settleable_mono _ _ subset_rfl le_rfl ?_ 
        (ih (show x ∈ cell t Γ i o from ⟨hx, (hzx i hi).symm.trans e⟩) (h o))
      rintro y ⟨rfl | hy, e⟩
      exacts [.inl rfl, .inr ⟨hy, e⟩]
    · refine settleable_mono _ _ subset_rfl le_rfl ?_ (h o)
      rintro y ⟨rfl | hy, e'⟩
      exacts [(e e').elim, ⟨hy, e'⟩]

namespace Examples

namespace NamedBit

variable {α : Type} [DecidableEq α]

/-- `none` reports the first coordinate, and `some i` whether the case is `(i, true)`. -/
def t : Option α → α × Bool → α ⊕ Bool
  | none, x => .inl x.1
  | some i, x => .inr (x.1 = i ∧ x.2)

theorem settleable_two : Settleable (fun x b => x.2 = b) (t (α := α)) Set.univ 2 Set.univ := by
  refine ⟨.ask none fun o => .ask (o.elim some fun _ => none) fun b => .done (b.elim (fun _ => true) id),
    ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩
  rintro _ _ ⟨a, b⟩ ⟨⟨-, rfl⟩, rfl⟩
  simp [t]

theorem sufficient_iff (J : Set (Option α)) :
    Sufficient (mentionSome fun x b => x.2 = b) t J Set.univ ↔ ∀ i, some i ∈ J := by
  constructor
  · intro h i
    by_contra hi
    obtain ⟨b, hb⟩ := h (i, true) trivial
    refine absurd ((hb (i, true) ⟨trivial, fun _ _ => rfl⟩).trans (hb (i, false) ⟨trivial, ?_⟩).symm) (by simp)
    rintro (_ | j) hj
    · rfl
    · simp [t, show i ≠ j from fun e => hi (e ▸ hj)]
  · rintro h ⟨a, b⟩ -
    refine ⟨b, fun y hy => ?_⟩
    have h1 := hy.2 _ (h a)
    have h2 := hy.2 _ (h y.1)
    simp only [t, Sum.inr.injEq, decide_eq_decide] at h1 h2
    grind

end NamedBit

namespace FollowPath

/-- The path of length `n` on which each step is what `x` holds at the place reached, latest step first. -/
def path (x : List O → O) (n : ℕ) : List O := (fun l => x l :: l)^[n] []

theorem settleable (n : ℕ) :
    Settleable (fun x y => path x n = y) (fun p (x : List O → O) => x p) Set.univ n Set.univ := by
  suffices ∀ (p : List O) (Γ : Set (List O → O)) (R : (List O → O) → List O → Prop),
      (∀ x ∈ Γ, R x ((fun l => x l :: l)^[n] p)) → Settleable R (fun p x => x p) Set.univ n Γ from
    this [] _ _ fun _ _ => rfl
  induction n with
  | zero => exact fun p _ _ h => (settleable_zero_iff ..).2 ⟨p, h⟩
  | succ n ih =>
    refine fun p Γ R h => (settleable_succ_iff ..).2 (.inr ⟨p, trivial, fun o => ih (o :: p) _ _ ?_⟩)
    rintro x ⟨hx, rfl⟩
    exact h x hx

theorem mem_of_sufficient [Nontrivial O] {n : ℕ} {J : Set (List O)}
    (h : Sufficient (mentionSome fun x y => path x n = y) (fun p (x : List O → O) => x p) J Set.univ) {p : List O}
    (hp : p.length < n) : p ∈ J := by
  classical
  by_contra hpJ
  obtain ⟨a, b, hab⟩ := exists_pair_ne O
  let x (o : O) (l : List O) : O := if l = p then o else p.getD (p.length - 1 - l.length) a
  have hx (o : O) : ∀ j ≤ p.length, path (x o) j = p.drop (p.length - j) := fun j => by
    induction j with
    | zero => simp [path]
    | succ j ih =>
      intro hj
      rw [path, Function.iterate_succ_apply', ← path, ih (by omega),
        show p.length - j = p.length - (j + 1) + 1 by omega,
        List.drop_eq_getElem_cons (i := p.length - (j + 1)) (by omega)]
      have : p.drop (p.length - (j + 1) + 1) ≠ p := fun e => by have := congrArg List.length e; simp at this; omega
      simp only [x, if_neg this, List.length_drop]
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 2; omega
  have hs (o : O) : o :: p <:+ path (x o) n := by
    have h1 : path (x o) (p.length + 1) = o :: p := by
      rw [path, Function.iterate_succ_apply', ← path, hx o _ le_rfl]; simp [x]
    rw [← h1]
    clear h
    induction n, Nat.succ_le_of_lt hp using Nat.le_induction with
    | base => exact List.suffix_rfl
    | succ m hm ih => exact (ih hm).trans (by rw [path, path, Function.iterate_succ_apply']; exact List.suffix_cons ..)
  obtain ⟨y, hy⟩ := h (x a) trivial
  have h1 := hy (x a) ⟨trivial, fun _ _ => rfl⟩
  have h2 := hy (x b) ⟨trivial, fun l hl => by simp [x, show l ≠ p from fun e => hpJ (e ▸ hl)]⟩
  have := (List.suffix_of_suffix_length_le (h1 ▸ hs a) (h2 ▸ hs b) (by simp)).eq_of_length (by simp)
  exact hab (List.cons.inj this).1

theorem le_card_of_sufficient [Fintype O] [Nontrivial O] {n : ℕ} {K : Finset (List O)}
    (h : Sufficient (mentionSome fun x y => path x n = y) (fun p (x : List O → O) => x p) K Set.univ) :
    ∑ j ∈ Finset.range n, Fintype.card O ^ j ≤ K.card := by
  classical
  calc _ = ((Finset.range n).sigma fun j => (Finset.univ : Finset (List.Vector O j))).card := by simp [card_vector]
    _ ≤ K.card := Finset.card_le_card_of_injOn (fun v => v.2.1)
      (fun v hv => mem_of_sufficient h (by simpa [v.2.2] using hv)) ?_
  rintro ⟨i, v, rfl⟩ - ⟨j, w, rfl⟩ - (rfl : v = w)
  rfl

end FollowPath

namespace SomeTrue

variable {ι : Type} [Fintype ι]

theorem card_le_of_settleable {m : ℕ}
    (h : Settleable (fun (x : ι → Bool) b => b = true ↔ ∃ i, x i) (fun i x => x i) Set.univ m Set.univ) :
    Fintype.card ι ≤ m := by
  classical
  obtain ⟨σ, hw, hs⟩ := h
  obtain ⟨F, -, hF, y, hy⟩ := Settling.FreeAccess.certificate_of_settlesAt_card _ _ _ σ m _ (fun _ => false) hw
    ((settles_iff_forall_settlesAt ..).1 hs _ trivial)
  refine le_trans (Finset.card_le_card fun i _ => ?_) hF
  by_contra hi
  have h1 := (hy _ trivial fun _ _ => rfl).symm.trans (hy (fun j => decide (j = i)) trivial fun j hj => ?_)
  · simp at h1
  · simpa using fun e : j = i => hi (e ▸ hj)

theorem exists_settles_sum_lt [DecidableEq ι] : ∃ σ : Tree ι Bool Bool,
    settles (fun (x : ι → Bool) b => b = true ↔ ∃ i, x i) (fun i x => x i) σ Set.univ ∧
      ∑ x : ι → Bool, (Obstructions.trace (fun i x => x i) σ x).length < 2 * Fintype.card (ι → Bool) := by
  let σ : List ι → Tree ι Bool Bool :=
    List.foldr (fun i s => .ask i fun b => if b then .done true else s) (.done false)
  let len (L : List ι) (x : ι → Bool) : ℕ := (Obstructions.trace (fun i (x : ι → Bool) => x i) (σ L) x).length
  have hlen (i : ι) (L : List ι) (x : ι → Bool) : len (i :: L) x = 1 + if x i then 0 else len L x := by
    simp only [len, σ, List.foldr_cons, Obstructions.trace, List.length_cons]
    split <;> simp_all [Obstructions.trace, add_comm]
  have hsum : ∀ L : List ι, L.Nodup → ∑ x, len L x < 2 * Fintype.card (ι → Bool) := by
    intro L hL
    induction L with
    | nil => simp [len, σ, Obstructions.trace]
    | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
      have hup (x : ι → Bool) : len L (Function.update x i !x i) = len L x := by
        clear ih hL ‹(i :: L).Nodup›
        induction L with
        | nil => rfl
        | cons j L ih =>
          rw [List.mem_cons, not_or] at hi
          rw [hlen, hlen, ih hi.2, Function.update_of_ne (Ne.symm hi.1)]
      have hflip : ∑ x, (if x i then 0 else len L x) = ∑ x, if x i then len L x else 0 :=
        Finset.sum_nbij' (fun x => Function.update x i !x i) (fun x => Function.update x i !x i) (by simp) (by simp)
          (by simp) (by simp) fun x _ => by
            rw [hup]; cases h : x i <;> simp
      have hadd : ∑ x, (if x i then 0 else len L x) + ∑ x, (if x i then len L x else 0) = ∑ x, len L x := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by split <;> simp
      simp only [hlen, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have := ih hL
      omega
  refine ⟨σ Finset.univ.toList, ?_, hsum _ (Finset.nodup_toList _)⟩
  suffices ∀ (L : List ι) (Γ : Set (ι → Bool)), (∀ x ∈ Γ, ∀ i ∉ L, x i = false) →
      settles (fun x b => b = true ↔ ∃ i, x i) (fun i x => x i) (σ L) Γ from this _ _ (by simp)
  intro L
  induction L with
  | nil => exact fun Γ h x hx => by simp [h x hx]
  | cons i L ih =>
    rintro Γ h (_ | _)
    · refine ih _ fun x hx j hj => ?_
      obtain rfl | hji := eq_or_ne j i
      exacts [hx.2, h x hx.1 j (by simp [hji, hj])]
    · exact fun x hx => ⟨fun _ => ⟨i, hx.2⟩, fun _ => rfl⟩

end SomeTrue

end Examples

end Cascade.Choice.Transversal
