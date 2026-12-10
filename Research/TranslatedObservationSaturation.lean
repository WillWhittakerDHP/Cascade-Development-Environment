import Mathlib

/-!
# Translated observations: unions, saturation, readings, port contraction (B016)

Self-contained (Mathlib only).

* D1: translation `f '' ·` commutes with unions over a family, only `⊆` for intersections,
  with a strict example.
* D2: saturation criterion. A claim is *f-expressible* when it depends only on the translated
  key `(f '' X G, o G)`. Expressible claims (and their negations, and finite sequences of them)
  preserve equality of translated profiles under acceptance; conversely preservation on
  singleton families already forces expressibility. Concrete separation with four installations.
* D3: three readings of "the first exit was a" and their negations.
* D4: port contraction `E ⊔ {(p,q)}`: exact for unbounded reachability when `p ⟶* q`; exact for
  bounded reachability when `E p q`; a counterexample for bounded reachability with a 3-edge
  internal path.
-/

namespace TranslatedObservation

open Set Relation

/-! ## D1 -/
section D1
variable {Inst L L' : Type*}

/-- Translation commutes with the union over a family. -/
theorem translate_biUnion (f : L → L') (X : Inst → Set L) (𝓖 : Set Inst) :
    (⋃ G ∈ 𝓖, f '' X G) = f '' (⋃ G ∈ 𝓖, X G) :=
  (Set.image_iUnion₂ f fun G (_ : G ∈ 𝓖) => X G).symm

/-- Translation of the intersection is contained in the intersection of translations. -/
theorem translate_biInter_subset (f : L → L') (X : Inst → Set L) (𝓖 : Set Inst) :
    f '' (⋂ G ∈ 𝓖, X G) ⊆ ⋂ G ∈ 𝓖, f '' X G :=
  Set.image_iInter₂_subset _ _

/-- Example: two installations (indexed by `Bool`) with `X true = {true}`, `X false = {false}`,
merged to `Unit`. The merged outlet `()` lies in every translated set, no label lies in every
original set, and the inclusion of `translate_biInter_subset` is strict. -/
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

/-! ## D2 -/
section D2
variable {Inst L L' O : Type*}

/-- Translated profile of a family. -/
def TP (f : L → L') (X : Inst → Set L) (o : Inst → O) (𝓖 : Set Inst) : Set (Set L' × O) :=
  (fun G => (f '' X G, o G)) '' 𝓖

/-- `φ` is f-expressible: it depends only on `(f '' X G, o G)`. -/
def Expressible (f : L → L') (X : Inst → Set L) (o : Inst → O) (φ : Inst → Prop) : Prop :=
  ∀ G G', f '' X G = f '' X G' → o G = o G' → (φ G ↔ φ G')

/-- Expressibility in the "factors through the key" form. -/
theorem expressible_iff_factors (f : L → L') (X : Inst → Set L) (o : Inst → O)
    (φ : Inst → Prop) :
    Expressible f X o φ ↔ ∃ ψ : Set L' → O → Prop, ∀ G, φ G ↔ ψ (f '' X G) (o G) := by
  constructor
  · intro h
    refine ⟨fun s b => ∃ G, f '' X G = s ∧ o G = b ∧ φ G, fun G => ⟨fun hG => ⟨G, rfl, rfl, hG⟩, ?_⟩⟩
    rintro ⟨G', h1, h2, h3⟩
    exact (h G' G h1 h2).mp h3
  · rintro ⟨ψ, hψ⟩ G G' h1 h2
    rw [hψ, hψ, h1, h2]

theorem Expressible.not {f : L → L'} {X : Inst → Set L} {o : Inst → O} {φ : Inst → Prop}
    (h : Expressible f X o φ) : Expressible f X o (fun G => ¬ φ G) :=
  fun G G' h1 h2 => not_congr (h G G' h1 h2)

/-- Key lemma: for an expressible claim, the profile of the accepted subfamily is the profile
of the family intersected with the profile of the claim's extension. -/
theorem TP_inter_of_expressible {f : L → L'} {X : Inst → Set L} {o : Inst → O}
    {φ : Inst → Prop} (hφ : Expressible f X o φ) (𝓖 : Set Inst) :
    TP f X o (𝓖 ∩ {G | φ G}) = TP f X o 𝓖 ∩ TP f X o {G | φ G} := by
  apply Set.Subset.antisymm (Set.image_inter_subset _ _ _)
  rintro k ⟨⟨G, hG, rfl⟩, ⟨G', hG', hk⟩⟩
  simp only [Prod.mk.injEq] at hk
  exact ⟨G, ⟨hG, (hφ G' G hk.1 hk.2).mp hG'⟩, rfl⟩

/-- D2(i): accepting an expressible claim preserves equality of translated profiles. -/
theorem TP_accept_eq {f : L → L'} {X : Inst → Set L} {o : Inst → O} {φ : Inst → Prop}
    (hφ : Expressible f X o φ) {𝓖 𝓖' : Set Inst} (h : TP f X o 𝓖 = TP f X o 𝓖') :
    TP f X o (𝓖 ∩ {G | φ G}) = TP f X o (𝓖' ∩ {G | φ G}) := by
  rw [TP_inter_of_expressible hφ, TP_inter_of_expressible hφ, h]

/-- D2(i), negation: accepting the negation of an expressible claim also preserves it. -/
theorem TP_accept_not_eq {f : L → L'} {X : Inst → Set L} {o : Inst → O} {φ : Inst → Prop}
    (hφ : Expressible f X o φ) {𝓖 𝓖' : Set Inst} (h : TP f X o 𝓖 = TP f X o 𝓖') :
    TP f X o (𝓖 ∩ {G | ¬ φ G}) = TP f X o (𝓖' ∩ {G | ¬ φ G}) :=
  TP_accept_eq hφ.not h

/-- Accept a finite sequence of claims, in order. -/
def acceptAll (𝓖 : Set Inst) (φs : List (Inst → Prop)) : Set Inst :=
  φs.foldl (fun 𝓗 φ => 𝓗 ∩ {G | φ G}) 𝓖

/-- D2(i), sequences: a finite sequence of acceptances of expressible claims (each of which may
itself be a negation, by `Expressible.not`) preserves equality of translated profiles. -/
theorem TP_acceptAll_eq {f : L → L'} {X : Inst → Set L} {o : Inst → O}
    (φs : List (Inst → Prop)) (hφs : ∀ φ ∈ φs, Expressible f X o φ)
    {𝓖 𝓖' : Set Inst} (h : TP f X o 𝓖 = TP f X o 𝓖') :
    TP f X o (acceptAll 𝓖 φs) = TP f X o (acceptAll 𝓖' φs) := by
  induction φs generalizing 𝓖 𝓖' with
  | nil => exact h
  | cons φ φs ih =>
    simp only [acceptAll, List.foldl_cons]
    exact ih (fun ψ hψ => hφs ψ (List.mem_cons_of_mem _ hψ))
      (TP_accept_eq (hφs φ (List.mem_cons_self ..)) h)

/-- D2(ii): preservation on singleton families already forces expressibility. -/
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

/-- D2 (i)+(ii): the saturation criterion. A claim preserves equality of translated profiles
under acceptance for all families iff it is f-expressible. -/
theorem expressible_iff_preserves (f : L → L') (X : Inst → Set L) (o : Inst → O)
    (φ : Inst → Prop) :
    Expressible f X o φ ↔ ∀ 𝓖 𝓖' : Set Inst, TP f X o 𝓖 = TP f X o 𝓖' →
      TP f X o (𝓖 ∩ {G | φ G}) = TP f X o (𝓖' ∩ {G | φ G}) :=
  ⟨fun hφ _ _ h => TP_accept_eq hφ h,
   fun h => expressible_of_singleton_preserves fun G G' => h {G} {G'}⟩

/-! ### D2(iii): concrete separation -/

/-- Four installations. -/
inductive Inst4 | G1 | G2 | G3 | G4
  deriving DecidableEq

open Inst4

/-- Labels `a = true`, `b = false`. -/
def X4 : Inst4 → Set Bool
  | G1 => {true} | G2 => {false} | G3 => {true} | G4 => {false}

/-- "t reachable". -/
def o4 : Inst4 → Bool
  | G1 => true | G2 => false | G3 => false | G4 => true

/-- The translation merging both labels. -/
def merge : Bool → Unit := fun _ => ()

/-- The claim "a ∈ X G". -/
def claimA (G : Inst4) : Prop := true ∈ X4 G

/-- Necessary-o: every installation of the family has `o = true`. -/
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

/-- D2(iii): equal translated profiles, but after accepting "a ∈ X G" necessary-o holds for
`{G1,G2}` and fails for `{G3,G4}`; the accepted profiles also differ. -/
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

/-- Consequently "a ∈ X G" is not merge-expressible (witnessed by `G1`, `G4`). -/
theorem claimA_not_expressible : ¬ Expressible merge X4 o4 claimA := by
  intro h
  have := (h G1 G4 (by rw [merge_X4, merge_X4]) rfl).mp (by simp [claimA, X4])
  simp [claimA, X4] at this

end D2

/-! ## D3 -/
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

/-- Under consistency, the ∀-reading with a designation present forces the designated one. -/
theorem allR_imp_desR_of_isSome {X : Inst → Set L} {d : Inst → Option L}
    (hd : DesConsistent X d) {a : L} {G : Inst} (h : AllR X a G) {x : L} (hx : d G = some x) :
    DesR d a G := by
  have : x = a := h.2 (hd G x hx)
  simp [DesR, hx, this]

theorem not_exR_imp_not_allR {X : Inst → Set L} {a : L} {G : Inst} :
    ¬ ExR X a G → ¬ AllR X a G := mt allR_imp_exR

theorem not_exR_imp_not_desR {X : Inst → Set L} {d : Inst → Option L}
    (hd : DesConsistent X d) {a : L} {G : Inst} : ¬ ExR X a G → ¬ DesR d a G :=
  mt (desR_imp_exR hd)

/-- Negation of the coarse claim implies negation of the fine claim when `f a = D`. -/
theorem not_coarse_imp_not_exR {f : L → L'} {X : Inst → Set L} {a : L} {D : L'}
    (had : f a = D) {G : Inst} : ¬ CoarseR f X D G → ¬ ExR X a G :=
  fun h ha => h ⟨a, ha, had⟩

/-- The converse fails: `X = {false}`, `a = true`, both merged to `()`. -/
theorem not_exR_not_imp_not_coarse :
    ¬ ExR (fun _ : Unit => ({false} : Set Bool)) true () ∧
    CoarseR (fun _ : Bool => ()) (fun _ : Unit => ({false} : Set Bool)) () () := by
  refine ⟨by simp [ExR], ⟨false, rfl, rfl⟩⟩

/-! ### Counterexample installations for the negations -/

inductive InstH | H1 | H2 | H3 | H4
  deriving DecidableEq

open InstH

/-- `H1`: two exits, the other one designated; `H2`: exit `a` only, no designation;
`H3`: two exits, `a` designated; `H4`: no exit. (`a = true`.) -/
def XH : InstH → Set Bool
  | H1 => {true, false} | H2 => {true} | H3 => {true, false} | H4 => ∅

def dH : InstH → Option Bool
  | H1 => some false | H2 => none | H3 => some true | H4 => none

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

/-- The other direction of the ∀/designated separation (`H3`): designated without ∀. -/
theorem desR_not_imp_allR : DesR dH true H3 ∧ ¬ AllR XH true H3 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, hs⟩
  have : (false : Bool) ∈ ({true} : Set Bool) := hs (by simp [XH])
  simp at this

/-- Empty observation (`H4`): all three readings fail, all negations hold. -/
theorem empty_all_negations :
    ¬ ExR XH true H4 ∧ ¬ AllR XH true H4 ∧ ¬ DesR dH true H4 := by
  refine ⟨by simp [ExR, XH], ?_, by simp [DesR, dH]⟩
  rintro ⟨⟨x, hx⟩, _⟩
  simp [XH] at hx

end D3

/-! ## D4 -/
section D4
variable {V : Type*}

/-- Port contraction: the edges of `E` plus a free internal step `p → q`. -/
def contract (E : V → V → Prop) (p q : V) : V → V → Prop :=
  fun x y => E x y ∨ (x = p ∧ y = q)

/-- Unbounded reachability is unchanged by contraction when `q` is reachable from `p`. -/
theorem contract_reflTransGen_iff {E : V → V → Prop} {p q : V} (hpq : ReflTransGen E p q)
    (x y : V) : ReflTransGen (contract E p q) x y ↔ ReflTransGen E x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hab ih =>
      rcases hab with hab | ⟨rfl, rfl⟩
      · exact ih.tail hab
      · exact ih.trans hpq
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hab ih => exact ih.tail (Or.inl hab)

/-- Walks of exactly `n` edges. -/
def NReach (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, E x z ∧ NReach E n z y

/-- Bounded reachability: a walk of at most `n` edges. -/
def ReachLe (E : V → V → Prop) (x y : V) (n : ℕ) : Prop := ∃ m ≤ n, NReach E m x y

theorem NReach.mono {E E' : V → V → Prop} (hE : ∀ a b, E a b → E' a b) :
    ∀ {n x y}, NReach E n x y → NReach E' n x y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨z, hz, h⟩ => ⟨z, hE _ _ hz, NReach.mono hE h⟩

/-- Contraction never increases bounded distances. -/
theorem reachLe_contract_of_reachLe {E : V → V → Prop} {p q x y : V} {n : ℕ}
    (h : ReachLe E x y n) : ReachLe (contract E p q) x y n := by
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm, NReach.mono (fun a b hab => Or.inl hab) hr⟩

theorem contract_eq_of_edge {E : V → V → Prop} {p q : V} (h : E p q) : contract E p q = E := by
  funext x y
  apply propext
  constructor
  · rintro (hxy | ⟨rfl, rfl⟩)
    · exact hxy
    · exact h
  · exact Or.inl

/-- Bounded reachability is exact under contraction when the internal connection is one edge. -/
theorem contract_reachLe_iff_of_edge {E : V → V → Prop} {p q : V} (h : E p q) (x y : V)
    (n : ℕ) : ReachLe (contract E p q) x y n ↔ ReachLe E x y n := by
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
    ReflTransGen Epath 1 4 ∧ ReachLe (contract Epath 1 4) 0 4 2 ∧ ¬ ReachLe Epath 0 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((ReflTransGen.single (by unfold Epath; decide : Epath 1 2)).tail
      (by unfold Epath; decide : Epath 2 3)).tail (by unfold Epath; decide : Epath 3 4)
  · exact ⟨2, le_rfl, 1, Or.inl (by unfold Epath; decide), 4, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨m, hm, hr⟩
    have := NReach_Epath hr
    simp at this
    omega

end D4

end TranslatedObservation
