import CascadeMemory.Organization.Occupancy.EvictingWords
import Mathlib.GroupTheory.Congruence.Basic

/-!
# The monoid of repairs and installations under evicting occupancy

*It is a direct product.*  Constituent repairs and installations write and read different components, so words of
them act equally iff, given two conditions, they have the same last repairs and their installations act equally
(`runRI_action_eq_iff`); every pair of the two occurs (`exists_word`).

*Presentation of the installations.*  Given a condition, two words of installations act equally iff the equations `Law`
lead from one to the other (`runInstalls_eq_iff_conGen`).  All but one of them are between words of at most three
letters and hold for all types of roles and constituents.  The last says that a word that installs at every role,
or installs every constituent, loses what came before it.

A word that ends in `s` has a normal form: `s` preceded by one letter for each role and each constituent touched, then
the installations that nothing later undoes (`prod_eq_normal`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement.Evicting

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

/-! ## The direct product -/

/-- Run a word of constituent repairs and installations. -/
def runRI (σ : ECfg R K V) (w : List (RIOp R K V)) : ECfg R K V :=
  w.foldl (fun σ => fun | .rep k v => repair k v σ | .ins r k => install r k σ) σ

/-- The installations of a word. -/
def installs (w : List (RIOp R K V)) : List (R × K) :=
  w.filterMap fun | .rep _ _ => none | .ins r k => some (r, k)

theorem runRI_eq (σ : ECfg R K V) (w : List (RIOp R K V)) :
    (runRI σ w).occ = (runInstalls σ (installs w)).occ ∧
      (runRI σ w).cond = fun k => (lastRep k w).getD (σ.cond k) := by
  have occ (σ σ' : ECfg R K V) (h : σ.occ = σ'.occ) (w) : (runInstalls σ w).occ = (runInstalls σ' w).occ := by
    funext r; ext k; rw [runInstalls_occ_iff, runInstalls_occ_iff, h]
  induction w generalizing σ with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    rcases a with ⟨j, v⟩ | ⟨r, j⟩
    · refine ⟨(ih _).1.trans (occ (repair j v σ) σ rfl _), (ih (repair j v σ)).2.trans (funext fun k => ?_)⟩
      by_cases hk : k = j <;> rcases h : lastRep k w <;> simp_all [lastRep, headRep, repair]
    · exact ⟨(ih _).1, (ih (install r j σ)).2.trans (by simp [lastRep, headRep, install])⟩

theorem runRI_action_eq_iff [Nontrivial V] (w w' : List (RIOp R K V)) :
    (∀ σ : ECfg R K V, runRI σ w = runRI σ w') ↔ (∀ k, lastRep k w = lastRep k w') ∧
      ∀ σ : ECfg R K V, runInstalls σ (installs w) = runInstalls σ (installs w') := by
  refine ⟨fun h => ⟨fun k => option_eq_of_getD_eq fun v => ?_, fun σ => ext' ?_ ?_⟩, fun ⟨h, h'⟩ σ => ext' ?_ ?_⟩
  · have := congrFun (congrArg ECfg.cond (h ⟨fun _ => none, fun _ => v, by simp⟩)) k
    simpa only [runRI_eq] using this
  · rw [← (runRI_eq σ w).1, h, (runRI_eq σ w').1]
  · rw [runInstalls_cond, runInstalls_cond]
  · rw [(runRI_eq σ w).1, h', (runRI_eq σ w').1]
  · simp only [(runRI_eq _ _).2, h]

omit [DecidableEq R] in
theorem exists_word (u u' : List (RIOp R K V)) :
    ∃ w : List (RIOp R K V), (∀ k, lastRep k w = lastRep k u) ∧ installs w = installs u' := by
  induction u with
  | nil =>
    induction u' with
    | nil => exact ⟨[], fun _ => rfl, rfl⟩
    | cons a u' ih =>
      obtain ⟨w, h, h'⟩ := ih
      rcases a with ⟨k, v⟩ | ⟨r, k⟩
      · exact ⟨w, h, h'⟩
      · exact ⟨.ins r k :: w, by simp [lastRep, headRep, h], congrArg ((r, k) :: ·) h'⟩
  | cons a u ih =>
    obtain ⟨w, h, h'⟩ := ih
    rcases a with ⟨k, v⟩ | ⟨r, k⟩
    · exact ⟨.rep k v :: w, by simp [lastRep, h], h'⟩
    · exact ⟨w, by simp [lastRep, headRep, h], h'⟩

/-! ## The presentation -/

/-- The equations of the monoid of evicting installations; the letter `(r, k)` puts `k` into `r`. -/
inductive Law : List (R × K) → List (R × K) → Prop
  | idem (r k) : Law [(r, k), (r, k)] [(r, k)]
  | comm {r r' k k'} : r ≠ r' → k ≠ k' → Law [(r, k), (r', k')] [(r', k'), (r, k)]
  | absorb {r r' k k'} : r ≠ r' → k ≠ k' → Law [(r, k), (r, k'), (r', k)] [(r, k'), (r', k)]
  | role (r k k' j) : Law [(r, k), (r, k'), (r, j)] [(r, k'), (r, k), (r, j)]
  | constituent (k r r' s) : Law [(r, k), (r', k), (s, k)] [(r', k), (r, k), (s, k)]
  | emptied {r s k j} : r ≠ s → k ≠ j → Law [(r, k), (r, j), (s, j)] [(s, k), (r, j), (s, j)]
  | moved {r s k j} : r ≠ s → k ≠ j → Law [(r, k), (s, k), (s, j)] [(r, j), (s, k), (s, j)]
  | full (x) {w} : (∀ r, ∃ k, (r, k) ∈ w) ∨ (∀ k, ∃ r, (r, k) ∈ w) → Law (x :: w) w

theorem runInstalls_full {w : List (R × K)} (h : (∀ r, ∃ k, (r, k) ∈ w) ∨ (∀ k, ∃ r, (r, k) ∈ w))
    (σ σ' : ECfg R K V) (hc : σ.cond = σ'.cond) : runInstalls σ w = runInstalls σ' w := by
  refine ext' (funext fun r => Option.ext fun k => ?_) (by simp only [runInstalls_cond, hc])
  have : ¬ ∀ x ∈ w, x.1 ≠ r ∧ x.2 ≠ k := fun hw => by
    rcases h with h | h
    · obtain ⟨j, hj⟩ := h r; exact (hw _ hj).1 rfl
    · obtain ⟨s, hs⟩ := h k; exact (hw _ hs).2 rfl
  simp only [runInstalls_occ_iff, this, and_false]

theorem Law.sound {w w' : List (R × K)} (h : Law w w') (σ : ECfg R K V) : runInstalls σ w = runInstalls σ w' := by
  cases h
  case full h => exact runInstalls_full h _ _ rfl
  all_goals
    refine ext' (funext fun t => ?_) rfl
    simp only [runInstalls, List.foldl, install, evictOcc]
    grind

/-- The installations of a word that nothing later in it undoes. -/
def live : List (R × K) → List (R × K)
  | [] => []
  | x :: w => if ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2 then x :: live w else live w

theorem live_subset (w : List (R × K)) : live w ⊆ w := by
  induction w with
  | nil => simp [live]
  | cons x w ih => rw [live]; split_ifs <;> grind

theorem live_pairwise (w : List (R × K)) : (live w).Pairwise fun x y => y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    rw [live]; split_ifs with h
    exacts [.cons (fun y hy => h y (live_subset w hy)) ih, ih]

theorem mem_live_iff (x : R × K) (w : List (R × K)) :
    x ∈ live w ↔ ∃ p q, w = p ++ x :: q ∧ ∀ y ∈ q, y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
  induction w with
  | nil => simp [live]
  | cons a w ih =>
    have : x ∈ live (a :: w) ↔ (a = x ∧ ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2) ∨ x ∈ live w := by
      rw [live]; split_ifs <;> grind
    rw [this, ih]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨p, q, rfl, h⟩)
      exacts [⟨[], w, rfl, h⟩, ⟨a :: p, q, rfl, h⟩]
    · rintro ⟨_ | ⟨b, p⟩, q, e, h⟩ <;> obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exacts [.inl ⟨rfl, h⟩, .inr ⟨p, q, rfl, h⟩]

theorem mem_live_append (x : R × K) (u w : List (R × K)) :
    x ∈ live (u ++ w) ↔ x ∈ live w ∨ x ∈ live u ∧ ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
  induction u with
  | nil => simp [live]
  | cons a u ih => simp only [List.cons_append, live, List.forall_mem_append]; split_ifs <;> grind

/-- The roles and the constituents of the letters of a word. -/
def touched (w : List (R × K)) : List (R ⊕ K) := w.flatMap fun x => [.inl x.1, .inr x.2]

omit [DecidableEq R] [DecidableEq K] in
theorem mem_touched (w : List (R × K)) :
    (∀ r, .inl r ∈ touched w ↔ ∃ k, (r, k) ∈ w) ∧ ∀ k, .inr k ∈ touched w ↔ ∃ r, (r, k) ∈ w := by
  simp [touched, eq_comm]

section
variable {M : Type} [Monoid M] {f : R × K → M}

/-- The letter that touches a role or a constituent and is undone by `s`. -/
def touch (f : R × K → M) (s : R × K) : R ⊕ K → M := Sum.elim (fun r => f (r, s.2)) fun k => f (s.1, k)

/-- The letter `s` after letters that it undoes. -/
def normal (f : R × K → M) (s : R × K) (l : List (R ⊕ K)) : M := (l.map (touch f s)).prod * f s

variable (hf : ∀ {w w'}, Law w w' → (w.map f).prod = (w'.map f).prod)
include hf

theorem touch_comm (s : R × K) (i j : R ⊕ K) (z : M) :
    touch f s i * (touch f s j * (f s * z)) = touch f s j * (touch f s i * (f s * z)) := by
  obtain ⟨a, b⟩ := s
  have mix (r k) : f (r, b) * (f (a, k) * f (a, b)) = f (a, k) * (f (r, b) * f (a, b)) := by
    by_cases hr : r = a
    · subst hr; simpa using hf (.role r b k b)
    by_cases hk : k = b
    · subst hk; simpa using hf (.constituent k r a a)
    have := hf (.comm (r := r) (r' := a) (k := b) (k' := k) hr (Ne.symm hk))
    simpa [mul_assoc] using congrArg (· * f (a, b)) this
  have key : touch f (a, b) i * (touch f (a, b) j * f (a, b)) = touch f (a, b) j * (touch f (a, b) i * f (a, b)) := by
    rcases i with r | k <;> rcases j with r' | k'
    · simpa [touch] using hf (.constituent b r r' a)
    · exact mix r k'
    · exact (mix r' k).symm
    · simpa [touch] using hf (.role a k k' b)
  simpa [mul_assoc] using congrArg (· * z) key

theorem mul_normal (s : R × K) (l : List (R ⊕ K)) : f s * normal f s l = normal f s l := by
  have hs (z) : f s * (f s * z) = f s * z := by
    simpa [mul_assoc] using congrArg (· * z) (hf (.idem s.1 s.2))
  induction l with
  | nil => simpa [normal] using hs 1
  | cons i l ih =>
    have := touch_comm hf s (.inl s.1) i (normal f s l)
    rw [show touch f s (.inl s.1) = f s from rfl, hs, ih] at this
    simpa [normal, mul_assoc] using this

theorem touch_mul_normal (s : R × K) {i : R ⊕ K} {l : List (R ⊕ K)} (h : i ∈ l) :
    touch f s i * normal f s l = normal f s l := by
  have cons (j l) : normal f s (j :: l) = touch f s j * (f s * normal f s l) := by
    rw [mul_normal hf]; simp [normal, mul_assoc]
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [cons]
    rcases List.mem_cons.1 h with rfl | h
    · have : touch f s i * touch f s i = touch f s i := by
        rcases i with r | k <;> simpa [touch] using hf (.idem _ _)
      rw [← mul_assoc, this]
    · rw [touch_comm hf, mul_normal hf, ih h]

theorem normal_congr (s : R × K) {l l' : List (R ⊕ K)} (h : ∀ i, i ∈ l ↔ i ∈ l') : normal f s l = normal f s l' := by
  have perm {l l'} (h : l.Perm l') : normal f s l = normal f s l' := by
    induction h with
    | nil => rfl
    | cons i _ ih => simpa [normal, mul_assoc] using congrArg (touch f s i * ·) ih
    | swap i j l =>
      have := touch_comm hf s j i (normal f s l)
      rw [mul_normal hf] at this
      simpa [normal, mul_assoc] using this
    | trans _ _ h h' => exact h.trans h'
  have absorb {l l' : List (R ⊕ K)} (h : ∀ i ∈ l, i ∈ l') : normal f s (l ++ l') = normal f s l' := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have := touch_mul_normal hf s (List.mem_append_right l (h i (by simp)))
      rw [ih fun i hi => h i (by simp [hi])] at this
      rw [← this, ← ih fun i hi => h i (by simp [hi])]
      simp [normal, mul_assoc]
  rw [← absorb fun i => (h i).2, perm List.perm_append_comm, absorb fun i => (h i).1]

theorem prod_eq_normal (w : List (R × K)) (s : R × K) :
    ((w ++ [s]).map f).prod = normal f s (touched (w ++ [s])) * ((live (w ++ [s])).map f).prod := by
  obtain ⟨a, b⟩ := s
  have hs := hf (.idem a b)
  induction w with
  | nil => simp_all [touched, normal, live, touch]
  | cons y w ih =>
    obtain ⟨r, k⟩ := y
    set u := w ++ [(a, b)]
    have hn := mul_normal hf (a, b) (touched u)
    have hc : normal f (a, b) (touched ((r, k) :: u)) = f (r, b) * (f (a, k) * normal f (a, b) (touched u)) := by
      simp [normal, touched, touch, mul_assoc]
    have hm := touch_comm hf (a, b) (.inl r) (.inr k) (normal f (a, b) (touched u))
    simp only [touch, Sum.elim_inl, Sum.elim_inr, hn] at hm
    have law {w w'} (h : Law w w') := congrArg (· * normal f (a, b) (touched u)) (hf h)
    rw [List.cons_append, List.map_cons, List.prod_cons, ih, live, hc]
    split_ifs with h
    · have hab : a ≠ r ∧ b ≠ k := h (a, b) (by simp)
      have key : ∀ l ⊆ touched u, f (r, k) * normal f (a, b) l = normal f (a, b) l * f (r, k) := by
        intro l hl
        induction l with
        | nil => simpa [normal] using hf (.comm hab.1.symm hab.2.symm)
        | cons i l ih =>
          have hi : f (r, k) * touch f (a, b) i = touch f (a, b) i * f (r, k) := by
            have hi := hl List.mem_cons_self
            rcases i with r' | k'
            · obtain ⟨j, hj⟩ := ((mem_touched u).1 r').1 hi
              simpa [touch] using hf (.comm (h _ hj).1.symm hab.2.symm)
            · obtain ⟨j, hj⟩ := ((mem_touched u).2 k').1 hi
              simpa [touch] using hf (.comm hab.1.symm (h _ hj).2.symm)
          have ih := ih fun _ h => hl (List.mem_cons_of_mem _ h)
          simp only [normal, List.map_cons, List.prod_cons, mul_assoc] at ih ⊢
          rw [← ih, ← mul_assoc, hi, mul_assoc]
      have h1 := law (.comm hab.1 hab.2)
      have h2 := law (.absorb (r := a) (r' := r) (k := k) (k' := b) hab.1 hab.2.symm)
      have h3 := law (.absorb (r := r) (r' := a) (k := b) (k' := k) hab.1.symm hab.2)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc, hn] at h1 h2 h3
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, mul_assoc (f (r, b)), mul_assoc (f (a, k)),
        ← key _ (List.Subset.refl _), ← h1, h2, h1, h3]
    · rw [← mul_assoc]
      congr 1
      by_cases hr : r = a
      · subst hr; rw [hm, hn]
      by_cases hk : k = b
      · subst hk; rw [hn]
      have : .inl r ∈ touched u ∨ .inr k ∈ touched u := by
        rw [(mem_touched u).1, (mem_touched u).2]
        grind
      rcases this with h | h
      · have h1 := law (.emptied hr hk)
        have h2 := touch_mul_normal hf (a, b) h
        simp only [touch, Sum.elim_inl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
          hn] at h1 h2
        rw [hm, ← h1, h2]
      · have h1 := law (.moved hr hk)
        have h2 := touch_mul_normal hf (a, b) h
        simp only [touch, Sum.elim_inr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
          hn] at h1 h2
        rw [← h1, h2]

theorem prod_congr {w w' : List (R × K)} (ht : ∀ i, i ∈ touched w ↔ i ∈ touched w')
    (hl : ∀ x, x ∈ live w ↔ x ∈ live w') : (w.map f).prod = (w'.map f).prod := by
  rcases w.eq_nil_or_concat' with rfl | ⟨u, s, rfl⟩
  · cases w' with
    | nil => rfl
    | cons x w' => simpa [touched] using ht (.inl x.1)
  obtain ⟨p, q, rfl, hq⟩ := (mem_live_iff s w').1 ((hl s).1 ((mem_live_iff s _).2 ⟨u, [], rfl, by simp⟩))
  have hs : (((p ++ q) ++ [s]).map f).prod = ((p ++ s :: q).map f).prod := by
    have : f s * (q.map f).prod = (q.map f).prod * f s := by
      refine (Commute.list_prod_right _ _ fun x hx => ?_).eq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simpa [Commute, SemiconjBy] using hf (.comm (hq y hy).1.symm (hq y hy).2.symm)
    simp [this]
  have hl' x : x ∈ live (p ++ q ++ [s]) ↔ x ∈ live (p ++ s :: q) := by
    have : live (s :: q) = s :: live q := if_pos hq
    have hs : live [s] = [s] := rfl
    have hx : x ∈ live q → s.1 ≠ x.1 ∧ s.2 ≠ x.2 := fun h => (hq x (live_subset q h)).imp Ne.symm Ne.symm
    simp only [mem_live_append, this, hs, List.mem_cons, List.not_mem_nil]
    grind
  have nd (w : List (R × K)) : (live w).Nodup := (live_pairwise w).imp fun h e => h.1 (by rw [e])
  rw [← hs, prod_eq_normal hf, prod_eq_normal hf,
    normal_congr hf s fun i => (ht i).trans (show _ ↔ i ∈ touched (p ++ q ++ [s]) by
      simp [touched, or_assoc, or_left_comm, or_comm])]
  congr 1
  refine (((List.perm_ext_iff_of_nodup (nd _) (nd _)).2 fun x => (hl x).trans (hl' x).symm).map f).prod_eq' ?_
  refine List.pairwise_map.2 ((live_pairwise _).imp fun {x y} h => ?_)
  simpa [Commute, SemiconjBy] using hf (.comm h.1.symm h.2.symm)
end

theorem runInstalls_eq_iff_conGen [Nonempty V] (w w' : FreeMonoid (R × K)) :
    (∀ σ : ECfg R K V, runInstalls σ w.toList = runInstalls σ w'.toList) ↔
      conGen (fun u u' : FreeMonoid (R × K) => Law u.toList u'.toList) w w' := by
  let c : Con (FreeMonoid (R × K)) :=
    { r := fun u u' => ∀ σ : ECfg R K V, runInstalls σ u.toList = runInstalls σ u'.toList
      iseqv := ⟨fun _ _ => rfl, fun h σ => (h σ).symm, fun h h' σ => (h σ).trans (h' σ)⟩
      mul' := fun {u u' w w'} h h' σ => by
        simp only [runInstalls, FreeMonoid.toList_mul, List.foldl_append] at h h' ⊢
        rw [h, h'] }
  refine ⟨fun h => ?_, fun h => (Con.conGen_le (c := c)).2 (fun u u' h σ => h.sound σ) h⟩
  set d := conGen fun u u' : FreeMonoid (R × K) => Law u.toList u'.toList
  let f (x : R × K) : d.Quotient := (FreeMonoid.of x : FreeMonoid (R × K))
  have hd (u : FreeMonoid (R × K)) : (u.toList.map f).prod = (u : d.Quotient) := by
    induction u using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul x u ih => simp [ih, f]
  have hf {u u' : List (R × K)} (h : Law u u') : (u.map f).prod = (u'.map f).prod :=
    (hd (.ofList u)).trans (((Con.eq d).2 (ConGen.Rel.of _ _ h)).trans (hd (.ofList u')).symm)
  refine (Con.eq d).1 ((hd w).symm.trans (Eq.trans ?_ (hd w')))
  generalize w.toList = w, w'.toList = w' at h
  obtain ⟨v⟩ := ‹Nonempty V›
  let e : ECfg R K V := ⟨fun _ => none, fun _ => v, by simp⟩
  have occ (σ : ECfg R K V) (w) (x : R × K) : (runInstalls σ w).occ x.1 = some x.2 ↔
      x ∈ live w ∨ σ.occ x.1 = some x.2 ∧ ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
    rw [runInstalls_occ_iff, mem_live_iff]
  have h0 w x : (runInstalls e w).occ x.1 = some x.2 ↔ x ∈ live w := (occ e w x).trans (by simp [e])
  have hl x : x ∈ live w ↔ x ∈ live w' := by rw [← h0, h, h0]
  have hu {w w'} (h : ∀ σ : ECfg R K V, runInstalls σ w = runInstalls σ w') (hl : ∀ x, x ∈ live w → x ∈ live w')
      (x : R × K) (hx : ∀ y ∈ w', y.1 ≠ x.1 ∧ y.2 ≠ x.2) : ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2 := by
    let σ : ECfg R K V := ⟨fun r => if r = x.1 then some x.2 else none, fun _ => v, by grind⟩
    have := (occ σ w x).1 (h σ ▸ (occ σ w' x).2 (.inr ⟨by simp [σ], hx⟩))
    exact this.elim (fun h => ((hx x (live_subset w' (hl x h))).1 rfl).elim) And.right
  by_cases hx : ∃ x : R × K, ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2
  · obtain ⟨x, hx⟩ := hx
    have hx' := hu (fun σ => (h σ).symm) (fun x => (hl x).2) x hx
    refine prod_congr hf (fun i => ?_) hl
    have key (y : R × K) : (∀ z ∈ w, z.1 ≠ y.1 ∧ z.2 ≠ y.2) ↔ ∀ z ∈ w', z.1 ≠ y.1 ∧ z.2 ≠ y.2 :=
      ⟨hu (fun σ => (h σ).symm) (fun x => (hl x).2) y, hu h (fun x => (hl x).1) y⟩
    rcases i with r | k
    · have := key (r, x.2)
      simp only [mem_touched]
      grind
    · have := key (x.1, k)
      simp only [mem_touched]
      grind
  · have full {w : List (R × K)} (hw : ¬ ∃ x : R × K, ∀ y ∈ w, y.1 ≠ x.1 ∧ y.2 ≠ x.2) (u : List (R × K)) :
        ((u ++ w).map f).prod = (w.map f).prod := by
      induction u with
      | nil => rfl
      | cons x u ih =>
        refine (hf (.full x ?_)).trans ih
        by_contra hn
        simp only [not_or, not_forall, not_exists] at hn
        obtain ⟨⟨r, hr⟩, k, hk⟩ := hn
        have hr j (h : (r, j) ∈ w) := hr j (List.mem_append_right u h)
        have hk s (h : (s, k) ∈ w) := hk s (List.mem_append_right u h)
        refine hw ⟨(r, k), fun y hy => ⟨?_, ?_⟩⟩ <;> rintro rfl
        exacts [hr _ hy, hk _ hy]
    have hx' : ¬ ∃ x : R × K, ∀ y ∈ w', y.1 ≠ x.1 ∧ y.2 ≠ x.2 := fun ⟨x, h'⟩ => hx ⟨x, hu h (fun x => (hl x).1) x h'⟩
    rw [← full hx w', ← full hx' w]
    refine prod_congr hf (fun i => by simp [touched, or_comm]) fun x => ?_
    rw [mem_live_append, mem_live_append, hl]
    exact or_congr_right (iff_of_false (fun h => hx ⟨x, h.2⟩) fun h => hx' ⟨x, h.2⟩)

end Cascade.Organization.Occupancy.Replacement.Evicting
