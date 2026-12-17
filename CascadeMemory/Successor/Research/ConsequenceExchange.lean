import Mathlib

/-!
# Consequence systems: exchange, anti-exchange, embeddings and word representations

A *consequence system* on a type `E` of elementary facts is a closure operator
`cl : Set E → Set E` (extensive, monotone, idempotent).  We compare three instances
(identification of handles, directed reachability of arcs, requirement under a preorder)
with the free system, by two invariants (exchange, anti-exchange) and two kinds of
translation (elementwise embedding, word representation).

Choices made here:
* Identification uses *ordered* pairs `V × V`; `cl S` is the set of pairs related by
  `EqvGen` of `S` (so every loop `(x,x)` lies in `cl ∅`).
* Directed reachability uses arcs `V × V`; `cl S` is the set of pairs related by
  `Relation.TransGen` of `S` (no automatic loops).
* Requirement: `[Preorder E]`, `cl S = {a | ∃ s ∈ S, a ≤ s}` (lower closure).
-/

namespace ConsequenceExchange

open Set Function Relation

variable {E E' : Type*}

/-- A consequence system: a closure operator on sets of facts. -/
structure IsConsequence (cl : Set E → Set E) : Prop where
  ext : ∀ S, S ⊆ cl S
  mono : ∀ {S T : Set E}, S ⊆ T → cl S ⊆ cl T
  idem : ∀ S, cl (cl S) = cl S

/-- Exchange: `f ∈ cl (S ∪ {e})`, `f ∉ cl S` give `e ∈ cl (S ∪ {f})`. -/
def Exchange (cl : Set E → Set E) : Prop :=
  ∀ (S : Set E) (e f : E), f ∈ cl (insert e S) → f ∉ cl S → e ∈ cl (insert f S)

/-- Anti-exchange. -/
def AntiExchange (cl : Set E → Set E) : Prop :=
  ∀ (S : Set E) (e f : E), e ≠ f → e ∉ cl S → f ∉ cl S → f ∈ cl (insert e S) →
    e ∉ cl (insert f S)

/-- The free system: nothing follows but what is given. -/
def free (E : Type*) : Set E → Set E := fun S => S

/-- Elementwise embedding of `(E, cl)` into `(E', cl')`. -/
structure ElemEmbedding (cl : Set E → Set E) (cl' : Set E' → Set E') where
  φ : E → E'
  inj : Injective φ
  iff : ∀ (S : Set E) (e : E), e ∈ cl S ↔ φ e ∈ cl' (φ '' S)

/-- Word representation of `(E, cl)` in `(E', cl')`. -/
def WordRep (cl : Set E → Set E) (cl' : Set E' → Set E') (ψ : E → Set E') : Prop :=
  ∀ (S : Set E) (e : E), e ∈ cl S ↔ ψ e ⊆ cl' (⋃ s ∈ S, ψ s)

/-! ## 1. Backward transfer along elementwise embeddings -/

theorem exchange_of_embedding {cl : Set E → Set E} {cl' : Set E' → Set E'}
    (φ : ElemEmbedding cl cl') (h : Exchange cl') : Exchange cl := by
  intro S e f hf hfS
  rw [φ.iff, image_insert_eq] at hf
  rw [φ.iff] at hfS
  rw [φ.iff, image_insert_eq]
  exact h _ _ _ hf hfS

theorem antiExchange_of_embedding {cl : Set E → Set E} {cl' : Set E' → Set E'}
    (φ : ElemEmbedding cl cl') (h : AntiExchange cl') : AntiExchange cl := by
  intro S e f hne he hf hfe
  rw [φ.iff] at he hf ⊢
  rw [φ.iff, image_insert_eq] at hfe
  rw [image_insert_eq]
  exact h _ _ _ (φ.inj.ne hne) he hf hfe

/-! ## 3(d). The free system has both invariants -/

theorem free_isConsequence : IsConsequence (free E) :=
  ⟨fun _ => subset_rfl, fun h => h, fun _ => rfl⟩

theorem free_exchange : Exchange (free E) := by
  intro S e f hf hfS
  rcases hf with rfl | hf
  · exact mem_insert _ _
  · exact absurd hf hfS

theorem free_antiExchange : AntiExchange (free E) := by
  intro S e f hne _ hf hfe
  rcases hfe with rfl | hfe
  · exact absurd rfl hne
  · exact absurd hfe hf

/-! ## 2. Every consequence system has a word representation in a free system -/

/-- The word of `e`: the closed sets missing `e`. -/
def closedWord (cl : Set E → Set E) (e : E) : Set (Set E) := {C | cl C = C ∧ e ∉ C}

/-- `e ∈ cl S` iff every closed set missing `e` misses some member of `S`. -/
theorem wordRep_closed {cl : Set E → Set E} (hcl : IsConsequence cl) :
    WordRep cl (free (Set E)) (closedWord cl) := by
  intro S e
  show e ∈ cl S ↔ closedWord cl e ⊆ ⋃ s ∈ S, closedWord cl s
  constructor
  · rintro he C ⟨hC, heC⟩
    rw [mem_iUnion₂]
    by_contra hno
    apply heC
    have hSC : S ⊆ C := fun s hs => by
      by_contra hsC; exact hno ⟨s, hs, hC, hsC⟩
    have := hcl.mono hSC
    rw [hC] at this
    exact this he
  · intro hsub
    by_contra he
    obtain ⟨s, hs, _, hsn⟩ := mem_iUnion₂.1 (hsub ⟨hcl.idem S, he⟩)
    exact hsn (hcl.ext S hs)

universe u in
/-- Consequence alone, under word translation, carries neither failure: every
consequence system has a word representation into a system with both invariants. -/
theorem exists_wordRep_exchange_antiExchange {E : Type u} {cl : Set E → Set E}
    (hcl : IsConsequence cl) :
    ∃ (E'' : Type u) (cl'' : Set E'' → Set E'') (ψ : E → Set E''),
      IsConsequence cl'' ∧ Exchange cl'' ∧ AntiExchange cl'' ∧ WordRep cl cl'' ψ :=
  ⟨Set E, free (Set E), closedWord cl, free_isConsequence, free_exchange,
    free_antiExchange, wordRep_closed hcl⟩

/-! ## Triangles: a configuration that elementwise translations carry forward -/

/-- `e` follows from `{f, g}` but from neither alone, and `f` follows from `{e, g}`. -/
def Triangle (cl : Set E → Set E) (e f g : E) : Prop :=
  e ∈ cl {f, g} ∧ e ∉ cl {f} ∧ e ∉ cl {g} ∧ f ∈ cl {e, g}

/-- Triangles transfer forward along any map preserving and reflecting consequence
(injectivity is not used). -/
theorem triangle_map {cl : Set E → Set E} {cl' : Set E' → Set E'} (φ : E → E')
    (hφ : ∀ (S : Set E) (e : E), e ∈ cl S ↔ φ e ∈ cl' (φ '' S)) {e f g : E}
    (h : Triangle cl e f g) : Triangle cl' (φ e) (φ f) (φ g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hφ, image_pair] at h1 h4
  rw [hφ, image_singleton] at h2 h3
  exact ⟨h1, h2, h3, h4⟩

/-! ## Relations from sets of pairs -/

/-- The relation presented by a set of pairs. -/
def pairRel {V : Type*} (S : Set (V × V)) (x y : V) : Prop := (x, y) ∈ S

theorem eqvGen_le {V : Type*} {r p : V → V → Prop} (hp : Equivalence p)
    (h : ∀ x y, r x y → p x y) {x y : V} (hxy : EqvGen r x y) : p x y := by
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl x => exact hp.refl x
  | symm x y _ ih => exact hp.symm ih
  | trans x y z _ _ ih1 ih2 => exact hp.trans ih1 ih2

theorem eqvGen_equivalence {V : Type*} (r : V → V → Prop) : Equivalence (EqvGen r) :=
  ⟨fun x => .refl x, fun h => .symm _ _ h, fun h1 h2 => .trans _ _ _ h1 h2⟩

theorem eqvGen_mono' {V : Type*} {r s : V → V → Prop} (h : ∀ x y, r x y → s x y) {x y : V}
    (hxy : EqvGen r x y) : EqvGen s x y :=
  eqvGen_le (eqvGen_equivalence s) (fun x y hr => .rel _ _ (h x y hr)) hxy

theorem transGen_mono' {V : Type*} {r s : V → V → Prop} (h : ∀ x y, r x y → s x y)
    {x y : V} (hxy : TransGen r x y) : TransGen s x y := by
  induction hxy with
  | single h' => exact .single (h _ _ h')
  | tail _ h' ih => exact ih.tail (h _ _ h')

/-! ## 3(a). Identification -/

namespace Ident

variable {V : Type*}

/-- Identification of handles: `(x, y)` follows from `S` when `x` and `y` are related
by the equivalence relation generated by `S` (ordered pairs; loops always follow). -/
def cl (S : Set (V × V)) : Set (V × V) := {p | EqvGen (pairRel S) p.1 p.2}

theorem isConsequence : IsConsequence (cl (V := V)) where
  ext S p hp := .rel _ _ hp
  mono h p hp := eqvGen_mono' (fun _ _ hxy => h hxy) hp
  idem S := by
    ext ⟨x, y⟩
    constructor
    · intro h
      exact eqvGen_le (eqvGen_equivalence _) (fun a b hab => hab) h
    · intro h
      exact .rel _ _ h

/-- The relation obtained from `R` by adding the identification of `a` and `b`. -/
def twoStep (R : V → V → Prop) (a b : V) (x y : V) : Prop :=
  R x y ∨ (R x a ∧ R b y) ∨ (R x b ∧ R a y)

theorem twoStep_equivalence {R : V → V → Prop} (hR : Equivalence R) (a b : V) :
    Equivalence (twoStep R a b) := by
  refine ⟨fun x => Or.inl (hR.refl x), ?_, ?_⟩
  · rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (hR.symm h)
    · exact Or.inr (Or.inr ⟨hR.symm h2, hR.symm h1⟩)
    · exact Or.inr (Or.inl ⟨hR.symm h2, hR.symm h1⟩)
  · rintro x y z (h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩)
    · exact Or.inl (hR.trans h1 h2)
    · exact Or.inr (Or.inl ⟨hR.trans h1 h2, h2'⟩)
    · exact Or.inr (Or.inr ⟨hR.trans h1 h2, h2'⟩)
    · exact Or.inr (Or.inl ⟨h1, hR.trans h1' h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2'⟩)
    · exact Or.inl (hR.trans h1 h2')
    · exact Or.inr (Or.inr ⟨h1, hR.trans h1' h2⟩)
    · exact Or.inl (hR.trans h1 h2')
    · exact Or.inr (Or.inr ⟨h1, h2'⟩)

/-- Adding one pair `(a, b)` merges exactly the classes of `a` and `b`. -/
theorem eqvGen_insert {S : Set (V × V)} {a b x y : V}
    (h : EqvGen (pairRel (insert (a, b) S)) x y) : twoStep (EqvGen (pairRel S)) a b x y := by
  refine eqvGen_le (twoStep_equivalence (eqvGen_equivalence _) a b) ?_ h
  intro x y hxy
  simp only [pairRel, mem_insert_iff, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | hxy
  · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
  · exact Or.inl (.rel _ _ hxy)

/-- **3(a)** Identification has exchange, for every type of handles. -/
theorem exchange : Exchange (cl (V := V)) := by
  rintro S ⟨a, b⟩ ⟨u, v⟩ hf hfS
  have hD := eqvGen_insert hf
  have lift : ∀ {x y : V}, EqvGen (pairRel S) x y → EqvGen (pairRel (insert (u, v) S)) x y :=
    fun h => eqvGen_mono' (fun _ _ hxy => mem_insert_of_mem _ hxy) h
  have uv : EqvGen (pairRel (insert (u, v) S)) u v := .rel _ _ (mem_insert _ _)
  show EqvGen (pairRel (insert (u, v) S)) a b
  rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h hfS
  · exact .trans _ _ _ (.symm _ _ (lift h1)) (.trans _ _ _ uv (.symm _ _ (lift h2)))
  · exact .trans _ _ _ (lift h2) (.trans _ _ _ (.symm _ _ uv) (lift h1))

/-- Consequences of a single pair stay inside its block. -/
theorem block {u v x y : V} (h : EqvGen (pairRel {(u, v)}) x y) :
    x = y ∨ ((x = u ∨ x = v) ∧ (y = u ∨ y = v)) := by
  refine eqvGen_le (p := fun x y => x = y ∨ ((x = u ∨ x = v) ∧ (y = u ∨ y = v)))
    ⟨?_, ?_, ?_⟩ ?_ h
  · intro x; exact Or.inl rfl
  · rintro x y (h | ⟨hx, hy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩
  · rintro x y z (h1 | ⟨hx, hy⟩) (h2 | ⟨hy', hz⟩)
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr ⟨hy', hz⟩
    · subst h2; exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩
  · intro x y hxy
    simp only [pairRel, mem_singleton_iff, Prod.mk.injEq] at hxy
    exact Or.inr ⟨Or.inl hxy.1, Or.inr hxy.2⟩

theorem not_mem_cl_single {u v x y : V} (hxy : x ≠ y) (hx : x ≠ u ∧ x ≠ v ∨ y ≠ u ∧ y ≠ v) :
    (x, y) ∉ cl {(u, v)} := by
  intro h
  rcases block h with h | ⟨h1, h2⟩
  · exact hxy h
  · rcases hx with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases h1 with h1 | h1 <;> contradiction
    · rcases h2 with h2 | h2 <;> contradiction

/-- **3(a)** With three distinct handles, identification fails anti-exchange:
`S = {ab}`, `e = bc`, `f = ac`. -/
theorem not_antiExchange {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ AntiExchange (cl (V := V)) := by
  intro h
  refine h {(a, b)} (b, c) (a, c) (fun he => hab (congrArg Prod.fst he).symm)
    (not_mem_cl_single hbc (Or.inr ⟨Ne.symm hac, Ne.symm hbc⟩))
    (not_mem_cl_single hac (Or.inr ⟨Ne.symm hac, Ne.symm hbc⟩)) ?_ ?_
  · show EqvGen _ a c
    exact .trans _ _ _ (.rel _ _ (by simp [pairRel])) (.rel _ _ (by simp [pairRel]) : EqvGen _ b c)
  · show EqvGen _ b c
    exact .trans _ _ _ (.symm _ _ (.rel _ _ (by simp [pairRel]) : EqvGen _ a b))
      (.rel _ _ (by simp [pairRel]) : EqvGen _ a c)

/-- Ordered pairs give a degenerate failure already with two handles:
`S = ∅`, `e = (a, b)`, `f = (b, a)`. -/
theorem not_antiExchange_two {a b : V} (hab : a ≠ b) : ¬ AntiExchange (cl (V := V)) := by
  intro h
  have h0 : ∀ {x y : V}, EqvGen (pairRel (∅ : Set (V × V))) x y → x = y := fun hxy =>
    eqvGen_le (p := Eq) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun x y h => by simp [pairRel] at h) hxy
  refine h ∅ (a, b) (b, a) (fun he => hab (congrArg Prod.fst he))
    (fun he => hab (h0 he)) (fun he => hab (h0 he).symm) ?_ ?_
  · exact .symm _ _ (.rel _ _ (by simp [pairRel]))
  · exact .symm _ _ (.rel _ _ (by simp [pairRel]))

/-- In identification on three distinct handles, `ab`, `bc`, `ac` form a triangle. -/
theorem triangle {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Triangle (cl (V := V)) (a, c) (a, b) (b, c) := by
  refine ⟨?_, not_mem_cl_single hac (Or.inr ⟨Ne.symm hac, Ne.symm hbc⟩),
    not_mem_cl_single hac (Or.inl ⟨hab, hac⟩), ?_⟩
  · show EqvGen _ a c
    exact .trans _ _ _ (.rel _ _ (by simp [pairRel]) : EqvGen _ a b)
      (.rel _ _ (by simp [pairRel]))
  · show EqvGen _ a b
    exact .trans _ _ _ (.rel _ _ (by simp [pairRel]) : EqvGen _ a c)
      (.symm _ _ (.rel _ _ (by simp [pairRel])))

end Ident

/-! ## 3(b). Directed reachability -/

namespace Reach

variable {V : Type*}

/-- Directed reachability of arcs: `(x, y)` follows from `S` when there is a nonempty
directed path from `x` to `y` along arcs of `S` (`TransGen`; no automatic loops). -/
def cl (S : Set (V × V)) : Set (V × V) := {p | TransGen (pairRel S) p.1 p.2}

theorem isConsequence : IsConsequence (cl (V := V)) where
  ext S p hp := .single hp
  mono h p hp := transGen_mono' (fun _ _ hxy => h hxy) hp
  idem S := by
    ext ⟨x, y⟩
    constructor
    · intro h
      change TransGen (pairRel (cl S)) x y at h
      change TransGen (pairRel S) x y
      induction h with
      | single h' => exact h'
      | tail _ h' ih => exact ih.trans h'
    · intro h
      exact .single h

/-- A path starts at the tail of some arc and ends at the head of some arc. -/
theorem endpoints {S : Set (V × V)} {x y : V} (h : TransGen (pairRel S) x y) :
    (∃ w, (x, w) ∈ S) ∧ (∃ w, (w, y) ∈ S) := by
  induction h with
  | single h' => exact ⟨⟨_, h'⟩, ⟨_, h'⟩⟩
  | tail _ h' ih => exact ⟨ih.1, ⟨_, h'⟩⟩

/-- **3(b)** Reachability fails exchange: `S = {a→b}`, `e = b→c`, `f = a→c`. -/
theorem not_exchange {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) :
    ¬ Exchange (cl (V := V)) := by
  intro h
  have hf : (a, c) ∈ cl (insert (b, c) {(a, b)}) :=
    TransGen.tail (.single (by simp [pairRel])) (by simp [pairRel] : pairRel _ b c)
  have hfS : (a, c) ∉ cl {(a, b)} := by
    intro h'
    obtain ⟨-, w, hw⟩ := endpoints (S := {(a, b)}) (x := a) (y := c) h'
    simp only [mem_singleton_iff, Prod.mk.injEq] at hw
    exact hbc hw.2.symm
  have := h {(a, b)} (b, c) (a, c) hf hfS
  obtain ⟨⟨w, hw⟩, -⟩ := endpoints (S := insert (a, c) {(a, b)}) (x := b) (y := c) this
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hw
  rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact hab h1.symm

/-- **3(b)** Reachability fails anti-exchange: a 2-cycle `x ⇄ u`, `e = x→y`, `f = u→y`. -/
theorem not_antiExchange {x u y : V} (hxu : x ≠ u) (hyx : y ≠ x) (hyu : y ≠ u) :
    ¬ AntiExchange (cl (V := V)) := by
  intro h
  refine h {(x, u), (u, x)} (x, y) (u, y) (fun he => hxu (congrArg Prod.fst he)) ?_ ?_ ?_ ?_
  · intro h'
    obtain ⟨-, w, hw⟩ := endpoints h'
    simp [hyx, hyu] at hw
  · intro h'
    obtain ⟨-, w, hw⟩ := endpoints h'
    simp [hyx, hyu] at hw
  · exact TransGen.tail (.single (by simp [pairRel] : pairRel _ u x)) (by simp [pairRel])
  · exact TransGen.tail (.single (by simp [pairRel] : pairRel _ x u)) (by simp [pairRel])

/-- **4, key lemma** If `e` follows from `{f, g}` but from neither alone, then `f` does not
follow from `{e, g}`: reachability has no triangles. -/
theorem no_triangle_aux {e f g : V × V} (h1 : e ∈ cl {f, g}) (h2 : e ∉ cl {f})
    (h3 : e ∉ cl {g}) : f ∉ cl {e, g} := by
  intro h4
  have hef : e ≠ f := fun h => h2 (h ▸ isConsequence.ext _ (mem_singleton e))
  have heg : e ≠ g := fun h => h3 (h ▸ isConsequence.ext _ (mem_singleton e))
  obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := endpoints h1
  obtain ⟨⟨w3, hw3⟩, ⟨w4, hw4⟩⟩ := endpoints h4
  obtain ⟨p, q⟩ := e
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, ne_eq] at hw1 hw2 hw3 hw4 hef heg
  rcases hw1 with ⟨h1a, -⟩ | ⟨h1a, -⟩ <;> rcases hw2 with ⟨-, h2b⟩ | ⟨-, h2b⟩ <;>
    rcases hw3 with ⟨h3a, -⟩ | ⟨h3a, -⟩ <;> rcases hw4 with ⟨-, h4b⟩ | ⟨-, h4b⟩ <;>
    subst_vars <;> simp_all

theorem no_triangle (e f g : V × V) : ¬ Triangle (cl (V := V)) e f g :=
  fun ⟨h1, h2, h3, h4⟩ => no_triangle_aux h1 h2 h3 h4

end Reach

/-! ## 3(c). Requirement under a preorder -/

namespace Require

variable {E : Type*} [Preorder E]

/-- Requirement: the presence of `a` requires the presence of every `b ≤ a`; `cl S` is the
lower closure of `S`. -/
def cl (S : Set E) : Set E := {a | ∃ s ∈ S, a ≤ s}

theorem cl_eq_lowerClosure (S : Set E) : cl S = (lowerClosure S : Set E) := by
  ext a
  rw [SetLike.mem_coe, mem_lowerClosure]
  rfl

theorem isConsequence : IsConsequence (cl (E := E)) where
  ext S s hs := ⟨s, hs, le_rfl⟩
  mono h a := fun ⟨s, hs, has⟩ => ⟨s, h hs, has⟩
  idem S := by
    ext a
    constructor
    · rintro ⟨t, ⟨s, hs, hts⟩, hat⟩
      exact ⟨s, hs, hat.trans hts⟩
    · intro ha
      exact ⟨a, ha, le_rfl⟩

/-- **3(c)** Requirement has exchange iff the requirement relation is symmetric. -/
theorem exchange_iff : Exchange (cl (E := E)) ↔ ∀ a b : E, b ≤ a → a ≤ b := by
  constructor
  · intro h a b hba
    obtain ⟨s, hs, has⟩ := h ∅ a b ⟨a, mem_insert _ _, hba⟩ (fun ⟨_, hs, _⟩ => hs)
    rcases hs with rfl | hs
    · exact has
    · exact hs.elim
  · rintro hsym S e f ⟨s, hs, hfs⟩ hfS
    rcases hs with rfl | hs
    · exact ⟨f, mem_insert _ _, hsym _ _ hfs⟩
    · exact absurd ⟨s, hs, hfs⟩ hfS

/-- **3(c)** Exchange fails as soon as some `a` requires some `b` without the converse. -/
theorem not_exchange {a b : E} (hba : b ≤ a) (hab : ¬ a ≤ b) : ¬ Exchange (cl (E := E)) :=
  fun h => hab (exchange_iff.1 h a b hba)

/-- **3(c)** Requirement has anti-exchange iff the preorder is antisymmetric. -/
theorem antiExchange_iff : AntiExchange (cl (E := E)) ↔ ∀ a b : E, a ≤ b → b ≤ a → a = b := by
  constructor
  · intro h a b hab hba
    by_contra hne
    exact h ∅ a b hne (fun ⟨_, hs, _⟩ => hs) (fun ⟨_, hs, _⟩ => hs)
      ⟨a, mem_insert _ _, hba⟩ ⟨b, mem_insert _ _, hab⟩
  · rintro hanti S e f hne heS hfS ⟨s, hs, hfs⟩ ⟨t, ht, het⟩
    rcases hs with rfl | hs
    · rcases ht with rfl | ht
      · exact hne (hanti _ _ het hfs)
      · exact heS ⟨t, ht, het⟩
    · exact hfS ⟨s, hs, hfs⟩

theorem antiExchange_of_partialOrder {P : Type*} [PartialOrder P] :
    AntiExchange (cl (E := P)) :=
  antiExchange_iff.2 fun _ _ => le_antisymm

end Require

/-! ## 4. Separation of identification from reachability -/

/-- **4** No map at all (injective or not) translates identification on a type with three
distinct handles elementwise into directed reachability on any vertex type. -/
theorem no_map_ident_reach {V W : Type*} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (φ : V × V → W × W)
    (hφ : ∀ (S : Set (V × V)) (e : V × V), e ∈ Ident.cl S ↔ φ e ∈ Reach.cl (φ '' S)) : False :=
  Reach.no_triangle _ _ _ (triangle_map φ hφ (Ident.triangle hab hbc hac))

/-- **4** No elementwise embedding of three-handle identification into reachability. -/
theorem no_embedding_ident_reach (W : Type*) :
    IsEmpty (ElemEmbedding (Ident.cl (V := Fin 3)) (Reach.cl (V := W))) :=
  ⟨fun φ => no_map_ident_reach (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    φ.φ φ.iff⟩

/-- The word of an identification: both arcs between two distinct handles, nothing for a loop. -/
def identWord {V : Type*} (p : V × V) : Set (V × V) := {q | p.1 ≠ p.2 ∧ (q = p ∨ q = p.swap)}

section IdentWord

variable {V : Type*} (S : Set (V × V))

lemma identWord_rel {x y : V} :
    pairRel (⋃ s ∈ S, identWord s) x y ↔
      x ≠ y ∧ ((x, y) ∈ S ∨ (y, x) ∈ S) := by
  simp only [pairRel, mem_iUnion₂, identWord, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨s1, s2⟩, hs, hne, h⟩
    simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h hne
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl hs⟩
    · exact ⟨Ne.symm hne, Or.inr hs⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨(x, y), h, hne, Or.inl rfl⟩
    · exact ⟨(y, x), h, Ne.symm hne, Or.inr rfl⟩

lemma identWord_symm {x y : V} (h : TransGen (pairRel (⋃ s ∈ S, identWord s)) x y) :
    TransGen (pairRel (⋃ s ∈ S, identWord s)) y x := by
  have hs : ∀ {a b : V}, pairRel (⋃ s ∈ S, identWord s) a b →
      pairRel (⋃ s ∈ S, identWord s) b a := by
    intro a b hab
    rw [identWord_rel] at hab ⊢
    exact ⟨Ne.symm hab.1, hab.2.symm⟩
  induction h with
  | single h' => exact .single (hs h')
  | tail _ h' ih => exact TransGen.head (hs h') ih

lemma identWord_sound {x y : V} (h : TransGen (pairRel (⋃ s ∈ S, identWord s)) x y) :
    EqvGen (pairRel S) x y := by
  induction h with
  | single h' =>
    rcases ((identWord_rel S).1 h').2 with h | h
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)
  | tail _ h' ih =>
    refine .trans _ _ _ ih ?_
    rcases ((identWord_rel S).1 h').2 with h | h
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)

lemma identWord_complete {x y : V} (h : EqvGen (pairRel S) x y) :
    x = y ∨ TransGen (pairRel (⋃ s ∈ S, identWord s)) x y := by
  refine eqvGen_le (p := fun x y => x = y ∨ TransGen (pairRel (⋃ s ∈ S, identWord s)) x y)
    ⟨fun _ => Or.inl rfl, ?_, ?_⟩ ?_ h
  · rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (identWord_symm S h)
  · rintro x y z (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · by_cases hxz : x = z
      · exact Or.inl hxz
      · exact Or.inr (h1.trans h2)
  · intro x y hxy
    by_cases hne : x = y
    · exact Or.inl hne
    · exact Or.inr (.single ((identWord_rel S).2 ⟨hne, Or.inl hxy⟩))

end IdentWord

/-- **4** Identification has a word representation in reachability: a pair of distinct
handles goes to its two arcs, a loop to the empty word. -/
theorem wordRep_ident_reach {V : Type*} :
    WordRep (Ident.cl (V := V)) (Reach.cl (V := V)) identWord := by
  rintro S ⟨x, y⟩
  show EqvGen (pairRel S) x y ↔ identWord (x, y) ⊆ Reach.cl (⋃ s ∈ S, identWord s)
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun _ q hq => (hq.1 rfl).elim, fun _ => .refl _⟩
  · constructor
    · intro h ⟨q1, q2⟩ hq
      have ht := (identWord_complete S h).resolve_left hxy
      simp only [identWord, mem_ofPred_eq, Prod.mk.injEq, Prod.swap_prod_mk] at hq
      rcases hq.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht
      · exact identWord_symm S ht
    · intro h
      exact identWord_sound S (h ⟨hxy, Or.inl rfl⟩)

/-- The suggested word `{x→y, y→x}` without the loop exception is *not* a word
representation when reachability is `TransGen`: a loop follows from nothing in
identification, but its arc follows from nothing in reachability only if it is given. -/
theorem not_wordRep_ident_reach_naive {V : Type*} (x : V) :
    ¬ WordRep (Ident.cl (V := V)) (Reach.cl (V := V)) (fun p => {p, p.swap}) := by
  intro h
  have h1 : ((x, x) : V × V) ∈ Ident.cl ∅ := (EqvGen.refl x : EqvGen _ x x)
  have h2 := (h ∅ (x, x)).1 h1 (mem_insert _ _)
  obtain ⟨⟨w, hw⟩, -⟩ := Reach.endpoints h2
  simp at hw

/-! ## 5. Further non-embeddings from the transfer theorems -/

/-- **5** No elementwise embedding of reachability on three vertices into identification. -/
theorem no_embedding_reach_ident (W : Type*) :
    IsEmpty (ElemEmbedding (Reach.cl (V := Fin 3)) (Ident.cl (V := W))) :=
  ⟨fun φ => Reach.not_exchange (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
    (exchange_of_embedding φ Ident.exchange)⟩

/-- **5** No elementwise embedding of three-handle identification into a requirement system
whose requirement relation is a partial order. -/
theorem no_embedding_ident_require (W : Type*) [PartialOrder W] :
    IsEmpty (ElemEmbedding (Ident.cl (V := Fin 3)) (Require.cl (E := W))) :=
  ⟨fun φ => Ident.not_antiExchange (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) (antiExchange_of_embedding φ Require.antiExchange_of_partialOrder)⟩

/-- No elementwise embedding of a requirement system with a one-way requirement into
identification on any handles. -/
theorem no_embedding_require_ident {P : Type*} [Preorder P] {a b : P} (hba : b ≤ a)
    (hab : ¬ a ≤ b) (W : Type*) :
    IsEmpty (ElemEmbedding (Require.cl (E := P)) (Ident.cl (V := W))) :=
  ⟨fun φ => Require.not_exchange hba hab (exchange_of_embedding φ Ident.exchange)⟩

/-- Word representations reflect neither invariant: reachability on three vertices fails
both, yet has a word representation in a free system, which has both. -/
theorem wordRep_reflects_neither :
    ¬ Exchange (Reach.cl (V := Fin 3)) ∧ ¬ AntiExchange (Reach.cl (V := Fin 3)) ∧
      WordRep (Reach.cl (V := Fin 3)) (free _) (closedWord (Reach.cl (V := Fin 3))) ∧
      Exchange (free (Set (Fin 3 × Fin 3))) ∧ AntiExchange (free (Set (Fin 3 × Fin 3))) :=
  ⟨Reach.not_exchange (a := 0) (b := 1) (c := 2) (by decide) (by decide),
   Reach.not_antiExchange (x := 0) (u := 1) (y := 2) (by decide) (by decide) (by decide),
   wordRep_closed Reach.isConsequence, free_exchange, free_antiExchange⟩

end ConsequenceExchange
