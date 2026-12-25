import CascadeMemory.Language.ConsequenceSystems.ReachabilityContraction

/-!
# Elementwise embedding into directed reachability

A system that embeds elementwise into directed reachability derives nothing from no fact and only itself from one
fact (`ElemEmbedding.cl_empty_and_singleton`).  For every `N` a finite system has no embedding although all its
restrictions to at most `N` facts embed (`no_bounded_test_for_reach_embedding`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation

theorem ElemEmbedding.cl_empty_and_singleton {E W : Type*} {cl : Set E → Set E}
    (φ : ElemEmbedding cl (Reach.cl (V := W))) : cl ∅ = ∅ ∧ ∀ s, cl {s} = {s} := by
  constructor
  · ext e
    rw [φ.iff, image_empty, Reach.cl_empty]
    simp
  · intro s
    ext e
    rw [φ.iff, image_singleton, Reach.cl_singleton, mem_singleton_iff, mem_singleton_iff, φ.inj.eq_iff]

private theorem fst_injOn {W : Type*} {P : Set (W × W)} {e : W × W} (h : e ∈ Reach.cl P)
    (hmin : ∀ p ∈ P, e ∉ Reach.cl (P \ {p})) : InjOn Prod.fst P := by
  rintro ⟨w, x⟩ hx ⟨w', y⟩ hy hw
  obtain rfl : w = w' := hw
  by_contra hne
  let Q : Set (W × W) := {p ∈ P | p.1 ≠ w}
  have hQ : ∀ {p}, p.1 = w → Q ⊆ P \ {p} := fun hp q hq => ⟨hq.1, fun h => hq.2 (h ▸ hp)⟩
  have start : ∀ {a b}, TransGen (pairRel P) a b → TransGen (pairRel Q) a b ∨ ReflTransGen (pairRel Q) a w := by
    intro a b hab
    induction hab with
    | single h' =>
      by_cases ha : a = w
      · exact Or.inr (ha ▸ .refl)
      · exact Or.inl (.single ⟨h', ha⟩)
    | @tail b c _ h' ih =>
      rcases ih with ih | ih
      · by_cases hb : b = w
        · exact Or.inr (hb ▸ TransGen.to_reflTransGen ih)
        · exact Or.inl (.tail ih ⟨h', hb⟩)
      · exact Or.inr ih
  have finish : ∀ {a b}, TransGen (pairRel P) a b →
      TransGen (pairRel Q) a b ∨ ∃ z, (w, z) ∈ P ∧ ReflTransGen (pairRel Q) z b := by
    intro a b hab
    induction hab with
    | @single b h' =>
      by_cases ha : a = w
      · exact Or.inr ⟨b, ha ▸ h', .refl⟩
      · exact Or.inl (.single ⟨h', ha⟩)
    | @tail b c _ h' ih =>
      by_cases hb : b = w
      · exact Or.inr ⟨c, hb ▸ h', .refl⟩
      · exact ih.imp (fun ih => .tail ih ⟨h', hb⟩) fun ⟨z, hz, ih⟩ => ⟨z, hz, .tail ih ⟨h', hb⟩⟩
  have direct : TransGen (pairRel Q) e.1 e.2 → False := fun h' =>
    hmin _ hx (Reach.isConsequence.mono (hQ rfl) h')
  obtain ⟨z, hz, hb⟩ := (finish h).resolve_left direct
  have ha := (start h).resolve_left direct
  have use : ∀ v, (w, v) ∈ P → (w, z) ≠ (w, v) → False := fun v hv hzv => by
    have hm : ∀ a b, pairRel Q a b → pairRel (P \ {(w, v)}) a b := fun a b h => hQ rfl h
    exact hmin _ hv ((TransGen.tail' (ReflTransGen.mono hm _ _ ha) ⟨hz, hzv⟩).trans_left (ReflTransGen.mono hm _ _ hb))
  by_cases hzx : (w, z) = (w, x)
  · exact use y hy (hzx ▸ hne)
  · exact use x hx hzx

theorem Reach.injOn_of_irredundant {W : Type*} {P : Set (W × W)} {e : W × W} (h : e ∈ cl P)
    (hmin : ∀ p ∈ P, e ∉ cl (P \ {p})) : InjOn Prod.fst P ∧ InjOn Prod.snd P := by
  have rev : ∀ {S : Set (W × W)} {x y : W}, (x, y) ∈ cl (Prod.swap '' S) ↔ (y, x) ∈ cl S := by
    intro S x y
    change TransGen (pairRel (Prod.swap '' S)) x y ↔ TransGen (pairRel S) y x
    rw [show pairRel (Prod.swap '' S) = swap (pairRel S) by ext; simp [pairRel, swap], transGen_swap]
  refine ⟨fst_injOn h hmin, fun p hp q hq hpq => Prod.swap_injective ?_⟩
  refine fst_injOn (P := Prod.swap '' P) (e := e.swap) (rev.2 h) ?_ (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hpq
  rintro _ ⟨r, hr, rfl⟩ h'
  rw [← image_singleton, ← image_sdiff Prod.swap_injective] at h'
  exact hmin r hr (rev.1 h')

/-! ## Arcs in cyclic order and one arc more -/

namespace CyclicArcs

/-- Facts about `n` arcs in cyclic order: each arc, each composite of two consecutive arcs, one more arc `tail`, and
`whole`, the composite of the full round with `tail`. -/
inductive CyclicFact (n : ℕ)
  | arc (i : ZMod n)
  | double (i : ZMod n)
  | tail
  | whole
  deriving DecidableEq

variable {n : ℕ}

open CyclicFact

/-- One step along the unrolled cycle using a fact of `S`. -/
def Step (S : Set (CyclicFact n)) (x y : ℤ) : Prop :=
  (arc (x : ZMod n) ∈ S ∧ y = x + 1) ∨ (double (x : ZMod n) ∈ S ∧ y = x + 2)

/-- `double i` follows from `arc i` and `arc (i + 1)`; `whole` follows from `tail` and arcs or composites that go once
around the cycle. -/
def cl (S : Set (CyclicFact n)) : Set (CyclicFact n) := S ∪ {e | match e with
  | double i => arc i ∈ S ∧ arc (i + 1) ∈ S
  | whole => tail ∈ S ∧ ∃ x : ℤ, TransGen (Step S) x (x + n)
  | _ => False}

theorem isConsequence : IsConsequence (cl (n := n)) := by
  have bind : ∀ {S S' : Set (CyclicFact n)}, S ⊆ cl S' → cl S ⊆ cl S' := by
    intro S S' h
    have ha : ∀ i, arc i ∈ S → arc i ∈ S' := fun i hi => (h hi).resolve_right id
    have ht : tail ∈ S → tail ∈ S' := fun hi => (h hi).resolve_right id
    have hs : ∀ x y, Step S x y → TransGen (Step S') x y := by
      rintro x y (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
      · exact .single (Or.inl ⟨ha _ hx, rfl⟩)
      · rcases h hx with hx | hx
        · exact .single (Or.inr ⟨hx, rfl⟩)
        · refine .tail (.single (Or.inl ⟨hx.1, rfl⟩)) (Or.inl ⟨?_, by ring⟩)
          push_cast
          exact hx.2
    rintro e (he | he)
    · exact h he
    · cases e with
      | arc i => exact he.elim
      | double i => exact Or.inr ⟨ha _ he.1, ha _ he.2⟩
      | tail => exact he.elim
      | whole =>
        obtain ⟨h1, x, h2⟩ := he
        refine Or.inr ⟨ht h1, x, ?_⟩
        generalize x + (n : ℤ) = y at h2
        induction h2 with
        | single h' => exact hs _ _ h'
        | tail _ h' ih => exact ih.trans (hs _ _ h')
  exact ⟨fun S => subset_union_left, fun h => bind (h.trans subset_union_left),
    fun S => (bind subset_rfl).antisymm subset_union_left⟩

theorem Step.lt {S : Set (CyclicFact n)} {x y : ℤ} (h : TransGen (Step S) x y) : x < y := by
  induction h with
  | single h => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  | tail _ h ih => rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem Step.pass {S : Set (CyclicFact n)} {x y c : ℤ} (hc : double ((c - 1 : ℤ) : ZMod n) ∉ S)
    (h : TransGen (Step S) x y) (h1 : x ≤ c) (h2 : c ≤ y) :
    ReflTransGen (Step S) x c ∧ ReflTransGen (Step S) c y := by
  replace h := TransGen.to_reflTransGen h
  induction h with
  | refl => obtain rfl := le_antisymm h1 h2; exact ⟨.refl, .refl⟩
  | @tail w y hw h' ih =>
    by_cases hcw : c ≤ w
    · exact ⟨(ih hcw).1, (ih hcw).2.tail h'⟩
    · obtain rfl : c = y := by
        rcases h' with ⟨-, h'⟩ | ⟨hd, h'⟩
        · omega
        · by_contra hne
          exact hc (by rwa [show c - 1 = w by omega])
      exact ⟨hw.tail h', .refl⟩

theorem Step.shift {S : Set (CyclicFact n)} {x y : ℤ} (t : ℤ) (h : ReflTransGen (Step S) x y) :
    ReflTransGen (Step S) (x + n * t) (y + n * t) := by
  induction h with
  | refl => exact .refl
  | @tail w y _ h' ih =>
    refine ih.tail ?_
    have : ((w + n * t : ℤ) : ZMod n) = w := by push_cast; simp
    rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨this ▸ h, by ring⟩
    · exact Or.inr ⟨this ▸ h, by ring⟩

theorem Step.round {S : Set (CyclicFact n)} (hn : 0 < n) {K x : ℤ} (hK : double ((K - 1 : ℤ) : ZMod n) ∉ S)
    (h : TransGen (Step S) x (x + n)) : TransGen (Step S) K (K + n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨t, h1, h2⟩ : ∃ t : ℤ, x ≤ K + n * t ∧ K + n * t < x + n := by
    refine ⟨-((K - x) / n), ?_, ?_⟩
    · have := Int.emod_nonneg (K - x) hn'.ne'
      have := Int.emod_add_mul_ediv (K - x) n
      linarith [mul_neg (n : ℤ) ((K - x) / n)]
    · have := Int.emod_lt_of_pos (K - x) hn'
      have := Int.emod_add_mul_ediv (K - x) n
      linarith [mul_neg (n : ℤ) ((K - x) / n)]
  have hcast : (((K + n * t) - 1 : ℤ) : ZMod n) = ((K - 1 : ℤ) : ZMod n) := by push_cast; simp
  obtain ⟨p, q⟩ := Step.pass (by rwa [hcast]) h h1 h2.le
  have r := Step.shift (-t) (q.trans (by simpa using Step.shift 1 p))
  rcases reflTransGen_iff_eq_or_transGen.1 r with r | r
  · exfalso; linarith
  · convert r using 1 <;> ring

/-! ### Without one composite the system embeds -/

section Embedding

variable [NeZero n] (K : ℤ)

/-- The point of `[K, K + n)` over `i`. -/
def pos (i : ZMod n) : ℤ := K + (i - (K : ZMod n)).val

theorem pos_cast (i : ZMod n) : ((pos K i : ℤ) : ZMod n) = i := by simp [pos]

theorem pos_range (i : ZMod n) : K ≤ pos K i ∧ pos K i < K + n := by
  have := ZMod.val_lt (i - (K : ZMod n))
  constructor <;> simp only [pos] <;> omega

theorem pos_intCast {x : ℤ} (h1 : K ≤ x) (h2 : x < K + n) : pos K (x : ZMod n) = x := by
  have h := pos_range (n := n) K (x : ZMod n)
  have hd : (n : ℤ) ∣ pos K (x : ZMod n) - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [pos_cast]; simp
  obtain ⟨c, hc⟩ := hd
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have : c = 0 := by
    have h1' : n * c < n * 1 := by linarith
    have h2' : n * (-1) < n * c := by linarith
    have := lt_of_mul_lt_mul_left h1' hn.le
    have := lt_of_mul_lt_mul_left h2' hn.le
    omega
  subst this; linarith

/-- The arcs on a line that cut the cycle at `K`. -/
def toArc : CyclicFact n → ℤ × ℤ
  | arc i => (pos K i, pos K i + 1)
  | double i => (pos K i, pos K i + 2)
  | tail => (K + n, K + n + 1)
  | whole => (K, K + n + 1)

theorem toArc_injective (hn : 3 ≤ n) : Injective (toArc (n := n) K) := by
  have hp : ∀ i j : ZMod n, pos K i = pos K j → i = j := fun i j h => by
    rw [← pos_cast K i, h, pos_cast]
  have hr := pos_range (n := n) K
  rintro (i | i | _ | _) (j | j | _ | _) h <;> simp only [toArc, Prod.mk.injEq] at h <;>
    first
    | rfl
    | exact congrArg _ (hp _ _ h.1)
    | (exfalso; have := hr ‹_›; omega)
    | (exfalso; omega)

variable {K} {S : Set (CyclicFact n)}

private theorem arcs_cases (hK : double ((K - 1 : ℤ) : ZMod n) ∉ S) {x y : ℤ}
    (h : pairRel (toArc K '' S) x y) :
    (Step S x y ∧ K ≤ x ∧ x < K + n ∧ y ≤ K + n) ∨ (tail ∈ S ∧ x = K + n ∧ y = K + n + 1) ∨
      (whole ∈ S ∧ x = K ∧ y = K + n + 1) := by
  obtain ⟨e, he, h⟩ := h
  cases e with
  | arc i =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := pos_range K i
    exact Or.inl ⟨Or.inl ⟨by rwa [pos_cast], rfl⟩, this.1, this.2, by omega⟩
  | double i =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := pos_range K i
    refine Or.inl ⟨Or.inr ⟨by rwa [pos_cast], rfl⟩, this.1, this.2, ?_⟩
    by_contra hlt
    refine hK ?_
    have : K - 1 = pos K i - n := by omega
    rw [this]; push_cast; rw [pos_cast]; simpa using he
  | tail => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inl ⟨he, rfl, rfl⟩)
  | whole => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inr ⟨he, rfl, rfl⟩)

omit [NeZero n] in
private theorem arcs_lt {x y : ℤ} (h : TransGen (pairRel (toArc K '' S)) x y) : x < y := by
  have one : ∀ {x y}, pairRel (toArc K '' S) x y → x < y := by
    rintro x y ⟨e, -, h⟩
    cases e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> omega
  induction h with
  | single h => exact one h
  | tail _ h ih => exact ih.trans (one h)

private theorem arcs_of_step {x y : ℤ} (h : TransGen (Step S) x y) (h1 : K ≤ x) (h2 : y ≤ K + n) :
    TransGen (pairRel (toArc K '' S)) x y := by
  have one : ∀ {x y}, Step S x y → K ≤ x → y ≤ K + n → pairRel (toArc K '' S) x y := by
    rintro x y (⟨h, rfl⟩ | ⟨h, rfl⟩) h1 h2
    · exact ⟨_, h, by simp only [toArc]; rw [pos_intCast K h1 (by omega)]⟩
    · exact ⟨_, h, by simp only [toArc]; rw [pos_intCast K h1 (by omega)]⟩
  induction h with
  | single h => exact .single (one h h1 h2)
  | tail hw h ih =>
    have := Step.lt hw
    have := Step.lt (.single h)
    exact .tail (ih (by omega)) (one h (by omega) h2)

theorem mem_cl_iff_toArc (hn : 3 ≤ n) (hK : double ((K - 1 : ℤ) : ZMod n) ∉ S) {e : CyclicFact n}
    (he : e ≠ double ((K - 1 : ℤ) : ZMod n)) : e ∈ cl S ↔ toArc K e ∈ Reach.cl (toArc K '' S) := by
  have below : ∀ {i : ZMod n}, double i ≠ double ((K - 1 : ℤ) : ZMod n) → pos K i + 1 < K + n := by
    intro i he
    have hi := pos_range K i
    by_contra hlt
    refine he ?_
    have : K - 1 = pos K i - n := by omega
    rw [this]; push_cast; rw [pos_cast]; simp
  constructor
  · rintro (h | h)
    · exact .single ⟨e, h, rfl⟩
    · cases e with
      | arc i => exact h.elim
      | tail => exact h.elim
      | whole =>
        obtain ⟨h1, x, h2⟩ := h
        exact .tail (arcs_of_step (Step.round (by omega) hK h2) le_rfl le_rfl) ⟨_, h1, rfl⟩
      | double i =>
        have hi := pos_range K i
        have hlt := below he
        refine .tail (b := pos K i + 1) (.single ⟨_, h.1, rfl⟩) ⟨_, h.2, ?_⟩
        have : pos K (i + 1) = pos K i + 1 := by
          have := pos_intCast (n := n) K (x := pos K i + 1) (by omega) hlt
          push_cast at this
          rwa [pos_cast] at this
        simp only [toArc, this]
        ring_nf
  · intro h
    have last : ∀ {x y : ℤ}, TransGen (pairRel (toArc K '' S)) x y →
        pairRel (toArc K '' S) x y ∨ ∃ w, TransGen (pairRel (toArc K '' S)) x w ∧ pairRel (toArc K '' S) w y := by
      intro x y h
      cases h with
      | single h => exact Or.inl h
      | tail h h' => exact Or.inr ⟨_, h, h'⟩
    have hback : ∀ {e : CyclicFact n}, pairRel (toArc K '' S) (toArc K e).1 (toArc K e).2 → e ∈ S := by
      rintro e ⟨f, hf, h⟩
      rwa [← toArc_injective K hn h]
    cases e with
    | arc i =>
      rcases last h with h | ⟨w, h1, h2⟩
      · exact Or.inl (hback h)
      · have := arcs_lt h1; have := arcs_lt (.single h2); simp only [toArc] at *; omega
    | tail =>
      rcases last h with h | ⟨w, h1, h2⟩
      · exact Or.inl (hback h)
      · have := arcs_lt h1; have := arcs_lt (.single h2); simp only [toArc] at *; omega
    | double i =>
      have hi := pos_range K i
      have hlt := below he
      rcases last h with h | ⟨w, h1, h2⟩
      · exact Or.inl (hback h)
      · have l1 := arcs_lt h1
        have l2 := arcs_lt (.single h2)
        simp only [toArc] at h1 h2 l1 l2
        obtain rfl : w = pos K i + 1 := by omega
        have h1 : pairRel (toArc K '' S) (pos K i) (pos K i + 1) := by
          rcases last h1 with h | ⟨w, h3, h4⟩
          · exact h
          · have := arcs_lt h3; have := arcs_lt (.single h4); omega
        refine Or.inr ⟨?_, ?_⟩
        · rcases arcs_cases hK h1 with ⟨h | h, -⟩ | h | h
          · simpa only [pos_cast] using h.1
          all_goals omega
        · rcases arcs_cases hK h2 with ⟨h | h, -⟩ | h | h
          · have := h.1; push_cast at this; rwa [pos_cast] at this
          all_goals omega
    | whole =>
      have key : ∀ {y : ℤ}, TransGen (pairRel (toArc K '' S)) K y →
          (y ≤ K + n ∧ TransGen (Step S) K y) ∨ (y = K + n + 1 ∧ whole ∈ cl S) := by
        intro y h
        induction h with
        | single h =>
          rcases arcs_cases hK h with h | h | h
          · exact Or.inl ⟨h.2.2.2, .single h.1⟩
          · omega
          · exact Or.inr ⟨h.2.2, Or.inl h.1⟩
        | tail hw h' ih =>
          have hw := arcs_lt hw
          rcases ih with ih | ih
          · rcases arcs_cases hK h' with h | ⟨h, rfl, rfl⟩ | h
            · exact Or.inl ⟨h.2.2.2, .tail ih.2 h.1⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨h, K, ih.2⟩⟩
            · omega
          · rcases arcs_cases hK h' with h | h | h <;> omega
      rcases key h with h | h
      · have := h.1; simp only [toArc] at this; omega
      · exact h.2

end Embedding

/-! ### The whole system does not embed -/

private theorem single_steps {S : Set (CyclicFact n)} (hS : ∀ i, double i ∉ S) {x y z : ℤ}
    (h : TransGen (Step S) x y) (h1 : x ≤ z) (h2 : z < y) : arc (z : ZMod n) ∈ S := by
  induction h with
  | single h =>
    rcases h with ⟨h, rfl⟩ | ⟨h, -⟩
    · rwa [show z = x by omega]
    · exact (hS _ h).elim
  | @tail w y _ h ih =>
    rcases h with ⟨h, rfl⟩ | ⟨h, -⟩
    · by_cases hz : z < w
      · exact ih hz
      · rwa [show z = w by omega]
    · exact (hS _ h).elim

theorem not_embedding (hn : 3 ≤ n) (W : Type*) :
    IsEmpty (ElemEmbedding (cl (n := n)) (Reach.cl (V := W))) := by
  refine ⟨fun φ => ?_⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 1 n).not.2 fun h => by have := Nat.le_of_dvd one_pos h; omega
    simpa using this
  have h2 : (2 : ZMod n) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 n).not.2 fun h => by have := Nat.le_of_dvd two_pos h; omega
    simpa using this
  let T : Set (CyclicFact n) := insert tail (range arc)
  have hT : ∀ i, double i ∉ T := by simp [T]
  have hwT : whole ∉ T := by simp [T]
  have hwhole : whole ∈ cl T := by
    refine Or.inr ⟨by simp [T], 0, ?_⟩
    have : ∀ m : ℕ, TransGen (Step T) 0 (0 + (m + 1 : ℕ)) := by
      intro m
      induction m with
      | zero => exact .single (Or.inl ⟨by simp [T], by simp⟩)
      | succ m ih => exact ih.tail (Or.inl ⟨by simp [T], by push_cast; ring⟩)
    have := this (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  have hmin : ∀ t ∈ T, whole ∉ cl (T \ {t}) := by
    rintro t ht (h | ⟨htail, x, hx⟩)
    · exact hwT h.1
    · rcases ht with rfl | ⟨j, rfl⟩
      · exact htail.2 rfl
      · have : NeZero n := ⟨by omega⟩
        have hr := pos_range (n := n) x j
        have := single_steps (S := T \ {arc j}) (fun i h => hT i h.1) hx hr.1 hr.2
        rw [pos_cast] at this
        exact this.2 rfl
  obtain ⟨hfst, hsnd⟩ := Reach.injOn_of_irredundant ((φ.iff _ _).1 hwhole) (P := φ.φ '' T) (by
    rintro _ ⟨t, ht, rfl⟩ h
    rw [← image_singleton, ← image_sdiff φ.inj] at h
    exact hmin t ht ((φ.iff _ _).2 h))
  have hT' : ∀ i, φ.φ (arc i) ∈ φ.φ '' T := fun i => ⟨_, by simp [T], rfl⟩
  have harc : ∀ {i j : ZMod n}, φ.φ (arc i) = φ.φ (arc j) → i = j := fun h => by
    simpa using φ.inj h
  have reachR_empty : ∀ {x y : W}, (x, y) ∈ ReachR.cl (∅ : Set (W × W)) → x = y := by
    intro x y h
    by_contra hxy
    rw [ReachR.mem_iff hxy, Reach.cl_empty] at h
    exact h
  have adj : ∀ i, (φ.φ (arc i)).2 = (φ.φ (arc (i + 1))).1 ∨ (φ.φ (arc (i + 1))).2 = (φ.φ (arc i)).1 := by
    intro i
    have hd : double i ∈ cl {arc i, arc (i + 1)} := Or.inr ⟨by simp, by simp⟩
    have hd1 : double i ∉ cl {arc i} := by
      rintro (h | h)
      · simp at h
      · exact h1 (by simpa using h.2)
    have hd2 : double i ∉ cl {arc (i + 1)} := by
      rintro (h | h)
      · simp at h
      · exact h1 (by simpa using h.1)
    rw [φ.iff, image_pair] at hd
    rw [φ.iff, image_singleton] at hd1 hd2
    rcases Reach.order_of_mem_pair (C := ∅) (by simpa using hd) (by simpa using hd1) (by simpa using hd2) with h | h
    · exact Or.inl (reachR_empty h.2.1)
    · exact Or.inr (reachR_empty h.2.1)
  have next : ∀ i, (∃ j, (φ.φ (arc i)).2 = (φ.φ (arc j)).1) ∧ ∃ j, (φ.φ (arc j)).2 = (φ.φ (arc i)).1 := by
    intro i
    have hne : i - 1 ≠ i + 1 := fun h => h2 (by linear_combination -h)
    have h3 := adj i
    have h4 := adj (i - 1)
    rw [sub_add_cancel] at h4
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · exact ⟨⟨_, h3⟩, ⟨_, h4⟩⟩
    · exact (hne (harc (hfst (hT' _) (hT' _) (h4.symm.trans h3)))).elim
    · exact (hne (harc (hsnd (hT' _) (hT' _) (h4.trans h3.symm)))).elim
    · exact ⟨⟨_, h4⟩, ⟨_, h3⟩⟩
  have htT : φ.φ tail ∈ φ.φ '' T := ⟨_, by simp [T], rfl⟩
  have hta : ∀ j, φ.φ tail ≠ φ.φ (arc j) := fun j h => by simpa using φ.inj h
  have key : ∀ {x y}, TransGen (pairRel (φ.φ '' T)) x y →
      ((x, y) = φ.φ tail) ∨ (TransGen (pairRel (φ.φ '' (T \ {tail}))) x y ∧ ∃ i, y = (φ.φ (arc i)).2) := by
    have hin : ∀ i, φ.φ (arc i) ∈ φ.φ '' (T \ {tail}) := fun i => ⟨_, by simp [T], rfl⟩
    intro x y h
    induction h with
    | single h =>
      obtain ⟨_, rfl | ⟨i, rfl⟩, h⟩ := h
      · exact Or.inl h.symm
      · exact Or.inr ⟨.single (by change _ ∈ _; rw [← h]; exact hin i), i, by rw [h]⟩
    | @tail b c _ h ih =>
      obtain ⟨_, rfl | ⟨i, rfl⟩, h⟩ := h
      · rcases ih with ih | ⟨-, i, hi⟩
        · have hb : x = b := congrArg Prod.fst (ih.trans h)
          exact Or.inl (hb ▸ h.symm)
        · obtain ⟨j, hj⟩ := (next i).1
          exact (hta j (hfst htT (hT' j) (by rw [← hj, ← hi, h]))).elim
      · rcases ih with ih | ⟨ih, -⟩
        · obtain ⟨j, hj⟩ := (next i).2
          exact (hta j (hsnd htT (hT' j) (by rw [hj, ← ih, h]))).elim
        · exact Or.inr ⟨.tail ih (by change _ ∈ _; rw [← h]; exact hin i), i, by rw [h]⟩
  rcases key ((φ.iff _ _).1 hwhole) with h | ⟨h, -⟩
  · exact hwT (φ.inj h ▸ by simp [T])
  · exact hmin tail (by simp [T]) ((φ.iff _ _).2 h)

end CyclicArcs

theorem no_bounded_test_for_reach_embedding (N : ℕ) :
    ∃ (E : Type) (_ : Finite E) (cl : Set E → Set E), IsConsequence cl ∧
      (∀ W : Type*, IsEmpty (ElemEmbedding cl (Reach.cl (V := W)))) ∧
      ∀ F : Set E, F.ncard ≤ N →
        Nonempty (ElemEmbedding (fun S : Set F => Subtype.val ⁻¹' cl (Subtype.val '' S)) (Reach.cl (V := ℤ))) := by
  let n := N + 3
  have hfin : Finite (CyclicArcs.CyclicFact n) := by
    refine Finite.of_injective (β := (ZMod n ⊕ ZMod n) ⊕ Bool)
      (fun | .arc i => .inl (.inl i) | .double i => .inl (.inr i) | .tail => .inr true | .whole => .inr false) ?_
    rintro (i | i | _ | _) (j | j | _ | _) h <;> simp_all
  refine ⟨CyclicArcs.CyclicFact n, hfin, CyclicArcs.cl, CyclicArcs.isConsequence,
    fun W => CyclicArcs.not_embedding (by omega) W, fun F hF => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ZMod n, CyclicArcs.CyclicFact.double k ∉ F := by
    by_contra hall
    push Not at hall
    have h1 : (range (CyclicArcs.CyclicFact.double (n := n))).ncard = n := by
      rw [← image_univ, ncard_image_of_injective _ fun i j h => by simpa using h, ncard_univ, Nat.card_zmod]
    have := ncard_le_ncard (range_subset_iff.2 hall) (toFinite F)
    omega
  let K : ℤ := (k.val : ℤ) + 1
  have hK : ((K - 1 : ℤ) : ZMod n) = k := by simp [K]
  refine ⟨⟨fun e => CyclicArcs.toArc K e.1, (CyclicArcs.toArc_injective K (by omega)).comp Subtype.val_injective,
    fun S e => ?_⟩⟩
  rw [← image_image (CyclicArcs.toArc K) Subtype.val S]
  refine CyclicArcs.mem_cl_iff_toArc (by omega) ?_ ?_
  · rintro ⟨f, -, hf⟩
    exact hk (hK ▸ hf ▸ f.2)
  · intro h
    exact hk (hK ▸ h ▸ e.2)

end Cascade.Language.ConsequenceSystems
