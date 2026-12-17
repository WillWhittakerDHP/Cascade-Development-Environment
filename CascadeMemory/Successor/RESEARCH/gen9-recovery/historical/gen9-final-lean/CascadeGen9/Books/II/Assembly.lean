/-!
# Book II — compatible assembly, derived-condition extension, hiding and replacement

STATUS: Prepared Gen9 placement; local Gen9 compilation and assessment are pending.
Inherited source: ASIMath/Assembly.lean in the exact closed V3Migration tree.
The original bytes, hash, prior verification scope and namespace-only mathematical diff are carried.
This chapter uses only types, maps and predicates: its assembly results require no time or dynamics.
The inherited terminology "present" below supplies an optional interpretation, not temporal axioms.
Core Lean only. The original CascadeLink bridge was not selected for this setup slice; do not
claim that bridge has been placed or reverified here. See CURRENT.md for recovery routes.

## Level of this file: generic structure

Nothing here mentions bearing, heat or any physical narrative.  Fix *types of formed presents*
`X₁ X₂ Wh` (an element is an already-formed present), boundary maps into a type `K` of boundary
descriptions, and readings `π₁ : Wh → X₁`, `π₂ : Wh → X₂` of a larger account's presents.

* `Compat` — two presents *match* when their boundaries agree (the pullback `X₁ ×_K X₂`).
* `Reconstructs` — every matching pair is the pair of readings of ONE larger present (the shared
  witness).  Pairwise possibility does not give this (`coarse_not_reconstructs`).
* `reconstructs_iff_mixingClosed` — with the two readings onto, reconstruction is exactly the
  keyed mixing-closure property at the key `b₁ ∘ π₁` (the shape of `Cascade.Reconstruction.
  KeyedMixingClosed`; connected to the actual Cascade declaration in `ASIMath.CascadeLink`).
* `chain_compat_assoc` — regrouping three presents along two boundaries.
* Derived-condition extension (`Ext`), graph versus implicit relation.
* Hiding and replacement: the outer context sees an inner account only through its *boundary
  image* `Img`; exact replacement is *equivalent* to equality of images over the class of outer
  contexts that read the inner account through the boundary (`replace_exact_iff_image_eq`).
-/

set_option autoImplicit false

namespace CascadeGen9.BookII

universe u v w x

/-! ## 1. Compatible assembly -/

section Assembly

variable {X₁ : Type u} {X₂ : Type v} {K : Type w}

/-- Two formed presents *match* at their boundaries (the pullback condition). -/
def Compat (b₁ : X₁ → K) (b₂ : X₂ → K) (x₁ : X₁) (x₂ : X₂) : Prop := b₁ x₁ = b₂ x₂

/-- **Reconstruction.**  Every matching pair of presents is the pair of readings of a single
present of the larger account `Wh`: the matching pair has a *shared witness*. -/
def Reconstructs {Wh : Type x} (b₁ : X₁ → K) (b₂ : X₂ → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ (x₁ : X₁) (x₂ : X₂), Compat b₁ b₂ x₁ x₂ → ∃ w : Wh, π₁ w = x₁ ∧ π₂ w = x₂

/-- Readings of one larger present always match: restriction yields a compatible pair.  This is the
*soundness* hypothesis tying the boundaries to the larger account. -/
def ReadsMatch {Wh : Type x} (b₁ : X₁ → K) (b₂ : X₂ → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ w : Wh, Compat b₁ b₂ (π₁ w) (π₂ w)

/-- Keyed mixing closure at the key `key` (same shape as `Cascade.Reconstruction.KeyedMixingClosed`):
two presents of the larger account with the same key can have their readings swapped. -/
def MixingClosed {Wh : Type x} (key : Wh → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ w w' : Wh, key w = key w' → ∃ w'' : Wh, key w'' = key w ∧ π₁ w'' = π₁ w ∧ π₂ w'' = π₂ w'

/-- Reconstruction implies mixing closure at the key `b₁ ∘ π₁`; no surjectivity is needed. -/
theorem mixingClosed_of_reconstructs {Wh : Type x} {b₁ : X₁ → K} {b₂ : X₂ → K}
    {π₁ : Wh → X₁} {π₂ : Wh → X₂} (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (hr : Reconstructs b₁ b₂ π₁ π₂) : MixingClosed (fun w => b₁ (π₁ w)) π₁ π₂ := by
  intro w w' hk
  have hc : Compat b₁ b₂ (π₁ w) (π₂ w') := by
    show b₁ (π₁ w) = b₂ (π₂ w')
    have h1 : b₁ (π₁ w') = b₂ (π₂ w') := hm w'
    have h2 : b₁ (π₁ w) = b₁ (π₁ w') := hk
    exact h2.trans h1
  obtain ⟨w'', h1, h2⟩ := hr _ _ hc
  refine ⟨w'', ?_, h1, h2⟩
  show b₁ (π₁ w'') = b₁ (π₁ w)
  rw [h1]

/-- Mixing closure implies reconstruction, when every present of each component is the reading of
some larger present. -/
theorem reconstructs_of_mixingClosed {Wh : Type x} {b₁ : X₁ → K} {b₂ : X₂ → K}
    {π₁ : Wh → X₁} {π₂ : Wh → X₂} (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (s₁ : ∀ x₁, ∃ w, π₁ w = x₁) (s₂ : ∀ x₂, ∃ w, π₂ w = x₂)
    (hc : MixingClosed (fun w => b₁ (π₁ w)) π₁ π₂) : Reconstructs b₁ b₂ π₁ π₂ := by
  intro x₁ x₂ hx
  obtain ⟨w, hw⟩ := s₁ x₁
  obtain ⟨w', hw'⟩ := s₂ x₂
  have hk : b₁ (π₁ w) = b₁ (π₁ w') := by
    have h1 : b₁ (π₁ w') = b₂ (π₂ w') := hm w'
    have h2 : b₁ (π₁ w) = b₂ x₂ := by rw [hw]; exact hx
    rw [h1, hw']
    exact h2
  obtain ⟨w'', _, h1, h2⟩ := hc w w' hk
  exact ⟨w'', h1.trans hw, h2.trans hw'⟩

/-- **Assembly adequacy = mixing closure at the boundary key** (for onto readings). -/
theorem reconstructs_iff_mixingClosed {Wh : Type x} {b₁ : X₁ → K} {b₂ : X₂ → K}
    {π₁ : Wh → X₁} {π₂ : Wh → X₂} (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (s₁ : ∀ x₁, ∃ w, π₁ w = x₁) (s₂ : ∀ x₂, ∃ w, π₂ w = x₂) :
    Reconstructs b₁ b₂ π₁ π₂ ↔ MixingClosed (fun w => b₁ (π₁ w)) π₁ π₂ :=
  ⟨mixingClosed_of_reconstructs hm, reconstructs_of_mixingClosed hm s₁ s₂⟩

/-- A boundary that determines the larger present (injective key on larger presents) reconstructs. -/
theorem mixingClosed_of_injective {Wh : Type x} {key : Wh → K} (π₁ : Wh → X₁) (π₂ : Wh → X₂)
    (hi : ∀ w w', key w = key w' → w = w') : MixingClosed key π₁ π₂ := by
  intro w w' hk
  have : w = w' := hi w w' hk
  subst this
  exact ⟨w, rfl, rfl, rfl⟩

end Assembly

/-! ### Adverse evidence: pairwise possibility is not a joint witness; a finer boundary repairs it

The larger account is two perfectly correlated bits (`Wh = Bool`, both components read the same bit). -/

section Adverse

/-- With the *coarse* boundary (everything has the same boundary `()`) the components of the
correlated account match pairwise but are not reconstructed: `true`/`false` match, yet no larger
present reads `true` on the left and `false` on the right. -/
theorem coarse_not_reconstructs :
    ¬ Reconstructs (X₁ := Bool) (X₂ := Bool) (K := Unit) (Wh := Bool)
        (fun _ => ()) (fun _ => ()) (fun w => w) (fun w => w) := by
  intro h
  obtain ⟨w, h1, h2⟩ := h true false rfl
  have h3 : true = false := h1.symm.trans h2
  exact absurd h3 (by decide)

/-- The coarse boundary is nevertheless *sound* (`ReadsMatch`): the failure is exactly that of the
boundary, not of the larger account. -/
theorem coarse_readsMatch :
    ReadsMatch (X₁ := Bool) (X₂ := Bool) (K := Unit) (Wh := Bool)
      (fun _ => ()) (fun _ => ()) (fun w => w) (fun w => w) := fun _ => rfl

/-- With the finer boundary `id` the same larger account is reconstructed. -/
theorem fine_reconstructs :
    Reconstructs (X₁ := Bool) (X₂ := Bool) (K := Bool) (Wh := Bool)
      (fun x => x) (fun x => x) (fun w => w) (fun w => w) := by
  intro x₁ x₂ h
  exact ⟨x₁, rfl, h⟩

end Adverse

/-! ## 2. Regrouping three presents along two boundaries -/

section Regroup

variable {X₁ : Type u} {X₂ : Type v} {X₃ : Type w} {K L : Type x}

/-- A triple of presents matching along two boundaries: `X₂` has a left boundary `l₂ : X₂ → K` and
a right boundary `r₂ : X₂ → L`. -/
def Chain (b₁ : X₁ → K) (l₂ : X₂ → K) (r₂ : X₂ → L) (b₃ : X₃ → L)
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) : Prop :=
  Compat b₁ l₂ x₁ x₂ ∧ Compat r₂ b₃ x₂ x₃

/-- Assembling left-first (the pair `(x₁,x₂)` first, then the right boundary of the middle) and
right-first agree: the two boundary conditions are independent conditions on the same middle
present.  No hypothesis is needed — and none of the larger-account reconstruction claims is made. -/
theorem chain_compat_assoc (b₁ : X₁ → K) (l₂ : X₂ → K) (r₂ : X₂ → L) (b₃ : X₃ → L)
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    (Compat b₁ l₂ x₁ x₂ ∧ Compat r₂ b₃ x₂ x₃) ↔ (Compat r₂ b₃ x₂ x₃ ∧ Compat b₁ l₂ x₁ x₂) :=
  And.comm

end Regroup

/-! ## 3. Derived-condition extension -/

section Extension

variable {P : Type u} {E : Type v}

/-- Adjoin a derived coordinate `e : E` to the presents of `Φ` by a relation `Δ`. -/
def Ext (Φ : P → Prop) (Δ : P → E → Prop) : P × E → Prop := fun q => Φ q.1 ∧ Δ q.1 q.2

/-- The extension is realizable exactly when some formed present has a completion. -/
theorem ext_realizable_iff (Φ : P → Prop) (Δ : P → E → Prop) :
    (∃ q, Ext Φ Δ q) ↔ ∃ p, Φ p ∧ ∃ e, Δ p e := by
  constructor
  · rintro ⟨⟨p, e⟩, h1, h2⟩
    exact ⟨p, h1, e, h2⟩
  · rintro ⟨p, h1, e, h2⟩
    exact ⟨(p, e), h1, h2⟩

/-- **Graph extension is conservative.**  When the relation is the graph of a function `g`, the
extended presents are in bijection with the formed presents (`fst` and `p ↦ (p, g p)`). -/
theorem ext_graph_conservative (Φ : P → Prop) (g : P → E) :
    (∀ p, Φ p → Ext Φ (fun p e => e = g p) (p, g p)) ∧
    (∀ q, Ext Φ (fun p e => e = g p) q → Φ q.1 ∧ q = (q.1, g q.1)) := by
  refine ⟨fun p hp => ⟨hp, rfl⟩, ?_⟩
  rintro ⟨p, e⟩ ⟨h1, h2⟩
  exact ⟨h1, by show (p, e) = (p, g p); rw [show e = g p from h2]⟩

/-- **Implicit extension need not be conservative.**  An implicit relation can have no completion at
a formed present (here `Δ` is never satisfied): `Φ` is realizable and `Ext Φ Δ` is not. -/
theorem ext_implicit_no_completion :
    (∃ p : Unit, (fun _ : Unit => True) p) ∧
      ¬ ∃ q, Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => False) q := by
  refine ⟨⟨(), trivial⟩, ?_⟩
  rintro ⟨q, _, h⟩
  exact h

/-- **Implicit extension can have several completions** at one formed present. -/
theorem ext_implicit_two_completions :
    Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => True) ((), true) ∧
    Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => True) ((), false) ∧
    (((), true) : Unit × Bool) ≠ ((), false) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by simp⟩

end Extension

/-! ## 4. Hiding and replacement: what an outer context can see of an inner account -/

section Replacement

variable {X : Type u} {K : Type v}

/-- The boundary image of an inner account: boundary values some formed inner present has. -/
def Img (b : X → K) (k : K) : Prop := ∃ x : X, b x = k

/-- An outer context reading the inner account only through the boundary: an outer family `Y` with
boundary `c : Y → K` and a requirement `Q y k` on an outer present and the boundary value. The
assembled account has the realizable presents `(y, x)` with `c y = b x` and `Q y (b x)`. -/
def Assembled {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) : Prop :=
  ∃ (y : Y) (x : X), c y = b x ∧ Q y (b x)

/-- Realizability of the assembled account depends on the inner account only through its boundary
image. -/
theorem assembled_iff_img {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) :
    Assembled c Q b ↔ ∃ (y : Y) (k : K), c y = k ∧ Q y k ∧ Img b k := by
  constructor
  · rintro ⟨y, x, h1, h2⟩
    exact ⟨y, b x, h1, h2, x, rfl⟩
  · rintro ⟨y, k, h1, h2, x, hx⟩
    subst hx
    exact ⟨y, x, h1, h2⟩

variable {X' : Type x}

/-- **Exact replacement.**  Replacing an inner account by another with the same boundary image
changes no assembled realizability. -/
theorem replace_exact {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) (b' : X' → K)
    (h : ∀ k, Img b k ↔ Img b' k) : Assembled c Q b ↔ Assembled c Q b' := by
  rw [assembled_iff_img, assembled_iff_img]
  constructor
  · rintro ⟨y, k, h1, h2, h3⟩
    exact ⟨y, k, h1, h2, (h k).1 h3⟩
  · rintro ⟨y, k, h1, h2, h3⟩
    exact ⟨y, k, h1, h2, (h k).2 h3⟩

/-- **Sound replacement (one-sided).**  Replacing an inner account by one whose boundary image is
contained in the original's preserves realizability of the assembled account. -/
theorem replace_sound {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) (b' : X' → K)
    (h : ∀ k, Img b' k → Img b k) : Assembled c Q b' → Assembled c Q b := by
  rw [assembled_iff_img, assembled_iff_img]
  rintro ⟨y, k, h1, h2, h3⟩
  exact ⟨y, k, h1, h2, h k h3⟩

/-- **Equality of boundary images is necessary and sufficient for exact replacement over the class
of all outer contexts that read the inner account through the boundary.**  (Necessity uses the one
outer present `Unit` that selects a single boundary value; the class of contexts is that of the
statement, not all conceivable contexts.) -/
theorem replace_exact_iff_image_eq (b : X → K) (b' : X' → K) :
    (∀ (Y : Type) (c : Y → K) (Q : Y → K → Prop), Assembled c Q b ↔ Assembled c Q b') ↔
      ∀ k, Img b k ↔ Img b' k := by
  constructor
  · intro h k
    have h1 := h Unit (fun _ => k) (fun _ _ => True)
    constructor
    · intro hk
      have : Assembled (fun _ : Unit => k) (fun _ _ => True) b := by
        obtain ⟨x, hx⟩ := hk
        exact ⟨(), x, hx.symm, trivial⟩
      obtain ⟨_, x', hx', _⟩ := h1.1 this
      exact ⟨x', hx'.symm⟩
    · intro hk
      have : Assembled (fun _ : Unit => k) (fun _ _ => True) b' := by
        obtain ⟨x, hx⟩ := hk
        exact ⟨(), x, hx.symm, trivial⟩
      obtain ⟨_, x', hx', _⟩ := h1.2 this
      exact ⟨x', hx'.symm⟩
  · intro h Y c Q
    exact replace_exact c Q b b' h

end Replacement

/-! ## Heterogeneous pooling: keyed pairs reconstruct automatically -/

section SigmaPair

/-- **Σ-pooling reconstructs.**  If two accounts carry their key `k` in a Σ-type and differ only in
their key-dependent hidden states `S₁ k`, `S₂ k`, the pair account `Σ k, S₁ k × S₂ k` reconstructs every
key-matching pair: the shared witness is automatic.  (This is the generic shape of heterogeneous pooling
of members hidden behind a shared key; it is free *because* the key is carried, and says nothing when
the key is dropped.) -/
theorem reconstructs_sigmaPair {K : Type} (S₁ S₂ : K → Type) :
    Reconstructs (X₁ := Σ k, S₁ k) (X₂ := Σ k, S₂ k) (K := K) Sigma.fst Sigma.fst
      (fun w : Σ k, S₁ k × S₂ k => ⟨w.1, w.2.1⟩) (fun w => ⟨w.1, w.2.2⟩) := by
  rintro ⟨k, s₁⟩ ⟨k', s₂⟩ h
  cases h
  exact ⟨⟨k, s₁, s₂⟩, rfl, rfl⟩

end SigmaPair

end CascadeGen9.BookII
