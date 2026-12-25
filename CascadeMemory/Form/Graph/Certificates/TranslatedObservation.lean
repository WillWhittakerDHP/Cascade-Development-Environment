import Mathlib
import Cascade.Excursion
import CascadeMemory.Form.Graph.DirectedReach

/-!
# Translated observations: unions, saturation, readings, port contraction

* Translating labels along `f` commutes with unions over a family (`Set.image_iUnion₂`). For intersections only
  `Set.image_iInter₂_subset` holds in general, and the inclusion can be strict (`translate_biInter_strict_example`).
* A claim is *f-expressible* when it depends only on the translated key `(f '' X G, o G)`. Accepting a claim preserves
  equality of translated profiles for all families iff the claim is expressible (`expressible_iff_preserves`);
  singleton families already decide this. Four installations show an inexpressible claim separating two families with
  equal translated profiles (`separation4`).
* "The first exit was `a`" has three readings, whose negations are not equivalent.
* `NReach E n x y` says that some walk of exactly `n` edges goes from `x` to `y`: composition (`NReach.trans`), the last
  edge (`nreach_succ_iff`), reachability (`reflTransGen_iff_nreach`), and the inductive form (`nreach_iff_steps`).
* Port contraction adds a free step `p → q` for an internal connection. It is exact for unbounded reachability when `q`
  is reachable from `p` (`DirectedReach.reach_add_eq_iff`), and for bounded reachability when `p → q` is an edge; with
  an internal path of three edges it adds a bounded verdict (`contract_reachLe_counterexample`).
-/

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Set Relation

/-! ## Translating unions and intersections -/
section D1
variable {Inst L L' : Type*}

theorem translate_biInter_strict_example :
    let X : Bool → Set Bool := fun G => {G}
    let f : Bool → Unit := fun _ => ()
    (∀ G, () ∈ f '' X G) ∧ (∀ l : Bool, ∃ G, l ∉ X G) ∧
    f '' (⋂ G ∈ (univ : Set Bool), X G) = ∅ ∧
    (⋂ G ∈ (univ : Set Bool), f '' X G) = univ ∧
    f '' (⋂ G ∈ (univ : Set Bool), X G) ≠ ⋂ G ∈ (univ : Set Bool), f '' X G := by
  intro X f
  have h1 : ∀ G, () ∈ f '' X G := fun G => ⟨G, rfl, rfl⟩
  have h2 : ∀ l : Bool, ∃ G, l ∉ X G := fun l => ⟨!l, by cases l <;> simp [X]⟩
  have h3 : f '' (⋂ G ∈ (univ : Set Bool), X G) = ∅ := by
    rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro l hl
    obtain ⟨G, hG⟩ := h2 l
    exact hG (Set.mem_iInter₂.mp hl G (Set.mem_univ _))
  have h4 : (⋂ G ∈ (univ : Set Bool), f '' X G) = univ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro G _
    exact h1 G
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h3, h4]
  exact (Set.empty_ne_univ)

end D1

/-! ## Expressible claims -/
section D2
variable {Inst L L' O : Type*}

/-- Translated profile of a family. `X G` is what installation `G` shows of its routes, for instance the labels of its
first exits; `o G` is what else is observed; `f` records several exits as one outlet. -/
def TP (f : L → L') (X : Inst → Set L) (o : Inst → O) (𝓖 : Set Inst) : Set (Set L' × O) :=
  (fun G => (f '' X G, o G)) '' 𝓖

/-- `φ` is f-expressible: it depends only on `(f '' X G, o G)`. -/
def Expressible (f : L → L') (X : Inst → Set L) (o : Inst → O) (φ : Inst → Prop) : Prop :=
  ∀ G G', f '' X G = f '' X G' → o G = o G' → (φ G ↔ φ G')

theorem TP_inter_of_expressible {f : L → L'} {X : Inst → Set L} {o : Inst → O}
    {φ : Inst → Prop} (hφ : Expressible f X o φ) (𝓖 : Set Inst) :
    TP f X o (𝓖 ∩ {G | φ G}) = TP f X o 𝓖 ∩ TP f X o {G | φ G} := by
  apply Set.Subset.antisymm (Set.image_inter_subset _ _ _)
  rintro k ⟨⟨G, hG, rfl⟩, ⟨G', hG', hk⟩⟩
  simp only [Prod.mk.injEq] at hk
  exact ⟨G, ⟨hG, (hφ G' G hk.1 hk.2).mp hG'⟩, rfl⟩

theorem TP_accept_eq {f : L → L'} {X : Inst → Set L} {o : Inst → O} {φ : Inst → Prop}
    (hφ : Expressible f X o φ) {𝓖 𝓖' : Set Inst} (h : TP f X o 𝓖 = TP f X o 𝓖') :
    TP f X o (𝓖 ∩ {G | φ G}) = TP f X o (𝓖' ∩ {G | φ G}) := by
  rw [TP_inter_of_expressible hφ, TP_inter_of_expressible hφ, h]

theorem expressible_of_singleton_preserves {f : L → L'} {X : Inst → Set L} {o : Inst → O}
    {φ : Inst → Prop}
    (h : ∀ G G' : Inst, TP f X o {G} = TP f X o {G'} →
      TP f X o ({G} ∩ {H | φ H}) = TP f X o ({G'} ∩ {H | φ H})) :
    Expressible f X o φ := by
  have one : ∀ G G', f '' X G = f '' X G' → o G = o G' → φ G → φ G' := by
    intro G G' h1 h2 hG
    have hTP : TP f X o {G} = TP f X o {G'} := by
      simp only [TP, Set.image_singleton, h1, h2]
    have hmem : (f '' X G, o G) ∈ TP f X o ({G} ∩ {H | φ H}) :=
      ⟨G, ⟨rfl, hG⟩, rfl⟩
    rw [h G G' hTP] at hmem
    obtain ⟨G'', ⟨hG'', hφ⟩, _⟩ := hmem
    rw [Set.mem_singleton_iff] at hG''
    exact hG'' ▸ hφ
  exact fun G G' h1 h2 => ⟨one G G' h1 h2, one G' G h1.symm h2.symm⟩

theorem expressible_iff_preserves (f : L → L') (X : Inst → Set L) (o : Inst → O)
    (φ : Inst → Prop) :
    Expressible f X o φ ↔ ∀ 𝓖 𝓖' : Set Inst, TP f X o 𝓖 = TP f X o 𝓖' →
      TP f X o (𝓖 ∩ {G | φ G}) = TP f X o (𝓖' ∩ {G | φ G}) :=
  ⟨fun hφ _ _ h => TP_accept_eq hφ h,
   fun h => expressible_of_singleton_preserves fun G G' => h {G} {G'}⟩

/-! ### An inexpressible claim that separates equal profiles -/

inductive Inst4 | G1 | G2 | G3 | G4
  deriving DecidableEq

open Inst4

/-- Labels `a = true`, `b = false`. -/
def X4 : Inst4 → Set Bool
  | G1 => {true} | G2 => {false} | G3 => {true} | G4 => {false}

/-- Whether the target `t` is reachable. -/
def o4 : Inst4 → Bool
  | G1 => true | G2 => false | G3 => false | G4 => true

/-- The translation merging both labels. -/
def merge : Bool → Unit := fun _ => ()

/-- The claim `a ∈ X G`. -/
def claimA (G : Inst4) : Prop := true ∈ X4 G

/-- Reachability of `t` is necessary: every installation of the family has `o4 = true`. -/
def NecO (𝓗 : Set Inst4) : Prop := ∀ G ∈ 𝓗, o4 G = true

theorem merge_X4 (G : Inst4) : merge '' X4 G = {()} := by
  cases G <;> simp [X4, merge, Set.image_singleton]

theorem TP4_eq : TP merge X4 o4 {G1, G2} = TP merge X4 o4 {G3, G4} := by
  simp only [TP, Set.image_insert_eq, Set.image_singleton, merge_X4, o4]
  exact Set.pair_comm _ _

theorem accept4_left : ({G1, G2} : Set Inst4) ∩ {G | claimA G} = {G1} := by
  ext G; cases G <;> simp [claimA, X4]

theorem accept4_right : ({G3, G4} : Set Inst4) ∩ {G | claimA G} = {G3} := by
  ext G; cases G <;> simp [claimA, X4]

theorem separation4 :
    TP merge X4 o4 {G1, G2} = TP merge X4 o4 {G3, G4} ∧
    NecO (({G1, G2} : Set Inst4) ∩ {G | claimA G}) ∧
    ¬ NecO (({G3, G4} : Set Inst4) ∩ {G | claimA G}) ∧
    TP merge X4 o4 (({G1, G2} : Set Inst4) ∩ {G | claimA G}) ≠
      TP merge X4 o4 (({G3, G4} : Set Inst4) ∩ {G | claimA G}) := by
  refine ⟨TP4_eq, ?_, ?_, ?_⟩
  · rw [accept4_left]; intro G hG; rw [Set.mem_singleton_iff] at hG; subst hG; rfl
  · rw [accept4_right]; intro h; exact absurd (h G3 rfl) (by decide)
  · rw [accept4_left, accept4_right]
    simp only [TP, Set.image_singleton, merge_X4, o4, ne_eq, Set.singleton_eq_singleton_iff,
      Prod.mk.injEq, true_and]
    decide

end D2

/-! ## Three readings of a first exit

The negation of the ∃-reading implies those of the other two, by contraposing `allR_imp_exR` and, for consistent
designations, `desR_imp_exR`. -/
section D3
variable {Inst L L' : Type*}

/-- ∃-reading: `a ∈ X G`. -/
def ExR (X : Inst → Set L) (a : L) (G : Inst) : Prop := a ∈ X G
/-- ∀-reading: `X G` nonempty and contained in `{a}`. -/
def AllR (X : Inst → Set L) (a : L) (G : Inst) : Prop := (X G).Nonempty ∧ X G ⊆ {a}
/-- Designated reading: `d G = some a`. -/
def DesR (d : Inst → Option L) (a : L) (G : Inst) : Prop := d G = some a
/-- Designations are among the observed labels. -/
def DesConsistent (X : Inst → Set L) (d : Inst → Option L) : Prop :=
  ∀ G x, d G = some x → x ∈ X G
/-- Coarse ∃-claim: `X G` meets `f⁻¹{D}`. -/
def CoarseR (f : L → L') (X : Inst → Set L) (D : L') (G : Inst) : Prop :=
  (X G ∩ f ⁻¹' {D}).Nonempty

theorem allR_imp_exR {X : Inst → Set L} {a : L} {G : Inst} (h : AllR X a G) : ExR X a G := by
  obtain ⟨⟨x, hx⟩, hsub⟩ := h
  have : x = a := hsub hx
  exact this ▸ hx

theorem desR_imp_exR {X : Inst → Set L} {d : Inst → Option L} (hd : DesConsistent X d)
    {a : L} {G : Inst} (h : DesR d a G) : ExR X a G := hd G a h

theorem allR_imp_desR_of_isSome {X : Inst → Set L} {d : Inst → Option L}
    (hd : DesConsistent X d) {a : L} {G : Inst} (h : AllR X a G) {x : L} (hx : d G = some x) :
    DesR d a G := by
  have : x = a := h.2 (hd G x hx)
  simp [DesR, hx, this]

theorem not_coarse_imp_not_exR {f : L → L'} {X : Inst → Set L} {a : L} {D : L'}
    (had : f a = D) {G : Inst} : ¬ CoarseR f X D G → ¬ ExR X a G :=
  fun h ha => h ⟨a, ha, had⟩

theorem not_exR_not_imp_not_coarse :
    ¬ ExR (fun _ : Unit => ({false} : Set Bool)) true () ∧
    CoarseR (fun _ : Bool => ()) (fun _ : Unit => ({false} : Set Bool)) () () := by
  refine ⟨by simp [ExR], ⟨false, rfl, rfl⟩⟩

/-! ### Counterexample installations for the negations -/

inductive InstH | H1 | H2 | H3
  deriving DecidableEq

open InstH

/-- `H1`: two exits, the other one designated; `H2`: exit `a` only, no designation;
`H3`: two exits, `a` designated. (`a = true`.) -/
def XH : InstH → Set Bool
  | H1 => {true, false} | H2 => {true} | H3 => {true, false}

def dH : InstH → Option Bool
  | H1 => some false | H2 => none | H3 => some true

theorem dH_consistent : DesConsistent XH dH := by
  intro G x h
  cases G <;> simp [dH, XH] at h ⊢

theorem negEx_not_iff_negAll : ¬ ∀ G, (¬ ExR XH true G ↔ ¬ AllR XH true G) := by
  intro h
  have := h H1
  have hall : ¬ AllR XH true H1 := by
    rintro ⟨_, hs⟩
    have : (false : Bool) ∈ ({true} : Set Bool) := hs (by simp [XH])
    simp at this
  exact (this.mpr hall) (by simp [ExR, XH])

theorem negEx_not_iff_negDes : ¬ ∀ G, (¬ ExR XH true G ↔ ¬ DesR dH true G) := by
  intro h
  exact ((h H1).mpr (by simp [DesR, dH])) (by simp [ExR, XH])

theorem negAll_not_iff_negDes : ¬ ∀ G, (¬ AllR XH true G ↔ ¬ DesR dH true G) := by
  intro h
  exact ((h H2).mpr (by simp [DesR, dH])) ⟨⟨true, by simp [XH]⟩, by simp [XH]⟩

theorem desR_not_imp_allR : DesR dH true H3 ∧ ¬ AllR XH true H3 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, hs⟩
  have : (false : Bool) ∈ ({true} : Set Bool) := hs (by simp [XH])
  simp at this

end D3

/-! ## Port contraction -/
section D4
variable {V : Type*}

/-! Port contraction is `Form.Graph.DirectedReach.add E p q`: the edges of `E` plus a free internal step `p → q`,
which discards how many steps the internal connection takes and the first exit of an internal connection that leaves the
region (`firstExits_not_kept_by_contraction`). -/

open Form.Graph.DirectedReach (add)

/-- Walks of exactly `n` edges: `Cascade.Excursion.Steps` by recursion on the length, in any universe. -/
def NReach (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, E x z ∧ NReach E n z y

/-- Bounded reachability: a walk of at most `n` edges. -/
def ReachLe (E : V → V → Prop) (x y : V) (n : ℕ) : Prop := ∃ m ≤ n, NReach E m x y

theorem NReach.mono {E E' : V → V → Prop} (hE : ∀ a b, E a b → E' a b) :
    ∀ {n x y}, NReach E n x y → NReach E' n x y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨z, hz, h⟩ => ⟨z, hE _ _ hz, NReach.mono hE h⟩

theorem NReach.trans {E : V → V → Prop} {m k : ℕ} {x y z : V} (h : NReach E m x y) (h' : NReach E k y z) :
    NReach E (m + k) x z := by
  induction m generalizing x with
  | zero => cases h; rwa [Nat.zero_add]
  | succ m ih =>
    obtain ⟨w, e, h⟩ := h
    exact Nat.add_right_comm m k 1 ▸ ⟨w, e, ih h⟩

theorem nreach_succ_iff {E : V → V → Prop} {n : ℕ} {x z : V} :
    NReach E (n + 1) x z ↔ ∃ y, NReach E n x y ∧ E y z := by
  induction n generalizing x with
  | zero => simp [NReach]
  | succ n ih =>
    exact ⟨fun ⟨a, e, h⟩ => let ⟨y, h, e'⟩ := ih.1 h; ⟨y, ⟨a, e, h⟩, e'⟩,
      fun ⟨y, ⟨a, e, h⟩, e'⟩ => ⟨a, e, ih.2 ⟨y, h, e'⟩⟩⟩

theorem reflTransGen_iff_nreach {E : V → V → Prop} {x y : V} : ReflTransGen E x y ↔ ∃ n, NReach E n x y := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, h, hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing x with
    | zero => exact h ▸ .refl
    | succ n ih => obtain ⟨z, hz, h⟩ := h; exact (ih h).head hz

theorem nreach_iff_steps {V : Type} {E : V → V → Prop} {n : ℕ} {x y : V} :
    NReach E n x y ↔ Excursion.Steps E n x y := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => exact h ▸ .nil _
    | succ n ih => obtain ⟨z, e, h⟩ := h; exact .cons e (ih h)
  · intro h
    induction h with
    | nil => rfl
    | cons e _ ih => exact ⟨_, e, ih⟩

theorem reachLe_contract_of_reachLe {E : V → V → Prop} {p q x y : V} {n : ℕ}
    (h : ReachLe E x y n) : ReachLe (add E p q) x y n := by
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm, NReach.mono (fun a b hab => Or.inl hab) hr⟩

theorem contract_eq_of_edge {E : V → V → Prop} {p q : V} (h : E p q) : add E p q = E := by
  funext x y
  apply propext
  constructor
  · rintro (hxy | ⟨rfl, rfl⟩)
    · exact hxy
    · exact h
  · exact Or.inl

theorem contract_reachLe_iff_of_edge {E : V → V → Prop} {p q : V} (h : E p q) (x y : V)
    (n : ℕ) : ReachLe (add E p q) x y n ↔ ReachLe E x y n := by
  rw [contract_eq_of_edge h]

/-! ### Counterexample: a 3-edge internal path -/

/-- The path `0 → 1 → 2 → 3 → 4` on `Fin 5`; `s = 0`, `p = 1`, `q = t = 4`. -/
def Epath (x y : Fin 5) : Prop := y.val = x.val + 1

theorem NReach_Epath : ∀ {m : ℕ} {x y : Fin 5}, NReach Epath m x y → y.val = x.val + m
  | 0, _, _, h => by simp [NReach] at h; simp [h]
  | _ + 1, _, _, ⟨z, hz, h⟩ => by
    have := NReach_Epath h
    simp only [Epath] at hz
    omega

theorem contract_reachLe_counterexample :
    ReflTransGen Epath 1 4 ∧ ReachLe (add Epath 1 4) 0 4 2 ∧ ¬ ReachLe Epath 0 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((ReflTransGen.single (by unfold Epath; decide : Epath 1 2)).tail
      (by unfold Epath; decide : Epath 2 3)).tail (by unfold Epath; decide : Epath 3 4)
  · exact ⟨2, le_rfl, 1, Or.inl (by unfold Epath; decide), 4, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨m, hm, hr⟩
    have := NReach_Epath hr
    simp at this
    omega

end D4

end Cascade.Form.Graph.Certificates.TranslatedObservation
