import Form.Witness
import Form.LeafClaimUniversal
import Cascade.Language.LeafClaims
import Cascade.Language.Sandwich

/-!
# Form.LeafClaimWitness — deciding leaf questions: bottoms, alternatives, idle leaves

## Extremal decision for leaf claims (`Claim.extremal`)

The map of the bottom completion into a completion is a homomorphism of interpretations of the
completion signature (`Cascade.Language.Completions.botHom`).  With the top (`toTopHom`), the completions
of a presentation of sound structure whose known connections and settled referents are resolved form
a family with a bottom and a top in the sense of extremal decision (§12), so a positive existential
leaf claim holds throughout the family iff it holds in the bottom, and somewhere iff it holds in
the top (`Claim.extremal`, a corollary of `Cascade.Language.extremal_decision`).

## When the bottom decides "no" (`Claim.possNo_bot`, `Claim.possNo_alts`)

On a resolved presentation, a positive existential claim can fail iff it fails in the bottom.  The
bottom has no idle leaves: every leaf in it is an attachment of a known connection or the one
leaf that a settled holder must have.  On a presentation that is not resolved the bottom need not
be a completion and can mislead (`Form.LeafClaimCases`); the finitely many resolved alternatives
(`Form.Pres.resolveAlts`) cover the family exactly, and a positive existential claim can fail iff it
fails in the bottom of one of them.

## Universal claims: idle leaves (`Claim.possNo_all`, `Claim.possNo_all_alts`)

"Every leaf of `x` satisfies `ψ`" with `ψ` positive existential is not positive existential and is
decided by neither extreme (`Form.LeafClaimCases`).  It can fail iff, for some holder `h` below `x`, `ψ`
fails for one **idle leaf** of `h` added to the bottom (`Pres.botWith`): a fresh leaf owned by `h`,
or `h` itself if `h` is a point.  Its possible yes is decided by the restricted tops
(`Form.LeafClaim.possYes_positive`).

## The exact procedure (`Claim.ask`, `Claim.ask_eq`)

For a question presupposing that the listed holders have leaves, whose body is positive
existential or a universal claim over a positive existential matrix, `Claim.ask` returns the
semantic verdict (`PQ.verdict`) — yes from the top (or one restricted top), no from the bottoms of
the resolved alternatives of the settled presentation (with idle leaves for universal bodies),
inapplicability from the bottoms of the resolved alternatives.  For a universal body, yes is decided
at the top restricted to the largest self-consistent set of holders (`Form.LeafClaim.possYes_all`).  It refuses malformed declarations,
undeclared holders or endpoints and unbound leaf variables as such, and bodies outside the two
classes as unsupported (`Claim.ask_refuses_unsupported`); it never answers outside its class.  The
number of resolved alternatives and of restricted tops can be exponential.

## Conservativity over Boolean questions (`ofLf`, `lVerdict_ofLf`)

Every Boolean question over route, existence and free atoms (`Form.Lf`) is a leaf question whose
base atoms are the free atoms (`ofLf`), with the same answer in every situation (`holds_ofLf`) and
therefore the same verdict (`lVerdict_ofLf`): the leaf form changes no answer of a Boolean
question, and the family of situations is the same.
-/

namespace Form
namespace LeafClaim
open Cascade.Language Cascade.Language.Completions

/-! ## The bottom as a homomorphism; extremal decision -/

/-- The bottom's map into a completion is a map of completions. -/
theorem leafMap_bot {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.Completes G) :
    ∃ f, LeafMap P P.bot G f := by
  obtain ⟨f, -, fE, fL⟩ := P.bot_hom hs hG
  exact ⟨f, ⟨fE, fun a ha => (fL a ha).1, fun a ha y hy => (fL a ha).2 y hy⟩⟩

/-- The completions of a presentation, as a family of interpretations of the completion signature. -/
def compFamily (P : Pres) : Set (Interp compSig ℕ) := {I | ∃ G, P.Completes G ∧ I = compInterp P G}

/-- **Extremal decision for leaf claims.** On a presentation of sound structure that is resolved,
a positive existential claim holds in every completion iff it holds in the bottom, and in some
completion iff it holds in the top. -/
theorem Claim.extremal {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) {φ : Claim}
    (hφ : φ.PosEx) :
    ((∀ G, P.Completes G → Claim.holds P G Env.empty φ) ↔ Claim.holds P P.bot Env.empty φ) ∧
      ((∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔ Claim.holds P P.top Env.empty φ) := by
  have hbot := P.bot_completes hr
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, hbot⟩
  have htop := P.top_completes h1 h2
  have ext := extremal_decision (Γ := compFamily P) (B := compInterp P P.bot) (T := compInterp P P.top)
    ⟨_, hbot, rfl⟩ ⟨_, htop, rfl⟩
    (by rintro I ⟨G, hG, rfl⟩; exact ⟨Cascade.Language.Completions.botHom hs hG⟩)
    (by rintro I ⟨G, hG, rfl⟩; exact ⟨toTopHom hG⟩)
    (Claim.translate_posEx hφ)
  obtain ⟨hall, hex⟩ := ext
  refine ⟨⟨fun h => ?_, fun h G hG => ?_⟩, ⟨fun ⟨G, hG, h⟩ => ?_, fun h => ⟨_, htop, h⟩⟩⟩
  · have := hall.1 (by rintro I ⟨G, hG, rfl⟩; exact (Claim.translate_correct hG φ _).2 (h G hG))
    exact (Claim.translate_correct hbot φ _).1 this
  · have := hall.2 ((Claim.translate_correct hbot φ _).2 h) _ ⟨G, hG, rfl⟩
    exact (Claim.translate_correct hG φ _).1 this
  · have := hex.1 ⟨_, ⟨G, hG, rfl⟩, (Claim.translate_correct hG φ _).2 h⟩
    exact (Claim.translate_correct htop φ _).1 this

/-- **Possible no at the bottom** (resolved presentations): a positive existential claim can fail
iff it fails in the bottom. -/
theorem Claim.possNo_bot {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) {φ : Claim}
    (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty φ) ↔ ¬ Claim.holds P P.bot Env.empty φ := by
  rw [← (Claim.extremal hs hr hφ).1]
  constructor
  · rintro ⟨G, hG, hn⟩ h; exact hn (h G hG)
  · intro h; by_contra hc; push Not at hc; exact h hc

/-! ## Alternatives: presentations that are not resolved -/

theorem Claim.holds_tree {P Q : Pres} (h : Pres.SameTree P Q) (G : Comp) (ρ : Env) (φ : Claim) :
    Claim.holds Q G ρ φ ↔ Claim.holds P G ρ φ :=
  PF.holds_den_congr (h.den G) some noBase φ ρ

/-- In every completion, a positive existential claim true in the bottom of a resolved alternative
covering it is true. -/
theorem Claim.of_alt_bot {P : Pres} (hs : P.struct = true) {A : Pres} (hA : A ∈ P.resolveAlts)
    {G : Comp} (hG : A.Completes G) {φ : Claim} (hφ : φ.PosEx) (h : Claim.holds P A.bot Env.empty φ) :
    Claim.holds P G Env.empty φ := by
  have ht := P.resolveAlts_tree hA
  have hsA : A.struct = true := by rw [P.resolveAlts_struct hA]; exact hs
  obtain ⟨f, hf⟩ := leafMap_bot hsA hG
  have hb := A.bot_completes (P.resolveAlts_resolved hA)
  have := holds_map_posEx (B := noBase) (B' := noBase) hf hb.edges (fun b _ => b.elim) φ Env.empty hφ
    ((Claim.holds_tree ht _ _ φ).2 h)
  exact (Claim.holds_tree ht _ _ φ).1 (by simpa [Claim.holds] using this)

/-- **Possible no over the resolved alternatives** (any presentation of sound structure): a positive
existential claim can fail iff it fails in the bottom of some resolved alternative. -/
theorem Claim.possNo_alts {P : Pres} (hs : P.struct = true) {φ : Claim} (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty φ) ↔
      ∃ A ∈ P.resolveAlts, ¬ Claim.holds P A.bot Env.empty φ := by
  constructor
  · rintro ⟨G, hG, hn⟩
    obtain ⟨A, hA, hAG⟩ := (P.resolveAlts_exact hs G).1 hG
    exact ⟨A, hA, fun h => hn (Claim.of_alt_bot hs hA hAG hφ h)⟩
  · rintro ⟨A, hA, hn⟩
    exact ⟨_, (P.resolveAlts_exact hs _).2 ⟨A, hA, A.bot_completes (P.resolveAlts_resolved hA)⟩, hn⟩

/-! ## Idle leaves -/

/-- The idle leaf added for the holder `h`: `h` itself if it is a point, otherwise a fresh leaf
above every leaf of the bottom. -/
def _root_.Form.Pres.idleLeaf (P : Pres) (h : Nat) : Nat := if P.isPoint h then h else P.freshBase

/-- **The bottom with one idle leaf of the holder `h`.** -/
def _root_.Form.Pres.botWith (P : Pres) (h : Nat) : Comp :=
  ⟨P.botLeaves ++ [P.idleLeaf h], fun a => if a = P.idleLeaf h then some h else P.botOwner a, P.botE⟩

section Idle
variable {P : Pres}

theorem botWith_owner_low {h a : Nat} (ha : a < P.freshBase) :
    (P.botWith h).owner a = P.botOwner a := by
  simp only [Pres.botWith]
  split
  · rename_i he
    subst he
    unfold Pres.idleLeaf at ha ⊢
    split at ha
    · rename_i hp
      simp only [hp, ite_true, Pres.botOwner, P.point_lt_base hp]
    · omega
  · rfl

theorem botWith_owner_idle (h : Nat) : (P.botWith h).owner (P.idleLeaf h) = some h := by
  simp [Pres.botWith]

theorem botWith_den_low {h y a : Nat} (ha : a < P.freshBase) :
    P.den (P.botWith h) y a ↔ P.den P.bot y a := by
  simp only [Pres.den, botWith_owner_low ha]; rfl

/-- The bottom with an idle leaf of a holder is a completion (resolved presentations). -/
theorem botWith_completes (hr : P.resolved = true) {h : Nat} (hh : P.isHolder h = true) :
    P.Completes (P.botWith h) := by
  have hb := P.bot_completes hr
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hm => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨h1, h2⟩ := hb.edges e he
    exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
  · rcases List.mem_append.1 ha with ha | ha
    · rw [botWith_owner_low (P.botLeaves_lt ha)] at ho
      exact hb.own a ha o ho
    · simp only [List.mem_singleton] at ha; subst ha
      rw [botWith_owner_idle] at ho
      cases ho
      exact ⟨hh, fun hp => by simp [Pres.idleLeaf, hp]⟩
  · obtain ⟨a, ha, hd⟩ := hb.pres x hx hm
    exact ⟨a, List.mem_append_left _ ha, (botWith_den_low (P.botLeaves_lt ha)).2 hd⟩
  · obtain ⟨h1, h2⟩ := hb.edges e he
    rw [botWith_owner_low (P.botLeaves_lt h1), botWith_owner_low (P.botLeaves_lt h2)]
    exact hb.lic e he
  · obtain ⟨f, hf, h1, h2⟩ := hb.kn e he
    obtain ⟨l1, l2⟩ := hb.edges f hf
    exact ⟨f, hf, (botWith_den_low (P.botLeaves_lt l1)).2 h1,
      (botWith_den_low (P.botLeaves_lt l2)).2 h2⟩

theorem botWith_edges (h : Nat) : ∀ e ∈ (P.botWith h).E,
    e.1 ∈ (P.botWith h).leaves ∧ e.2 ∈ (P.botWith h).leaves := by
  intro e he
  obtain ⟨h1, h2⟩ := P.bot_edges e he
  exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩

/-- The bottom with an idle leaf of `h` maps into every completion that has a leaf owned by `h`,
sending the idle leaf to that leaf. -/
theorem leafMap_botWith (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {h a : Nat}
    (ha : a ∈ G.leaves) (hao : G.owner a = some h) :
    ∃ g, LeafMap P (P.botWith h) G g ∧ g (P.idleLeaf h) = a := by
  obtain ⟨f, fid, fE, fL⟩ := P.bot_hom hs hG
  let g : Nat → Nat := fun b => if b = P.idleLeaf h then a else f b
  have hlow : ∀ b ∈ P.botLeaves, g b = f b := by
    intro b hb
    simp only [g]
    split
    · rename_i he
      subst he
      unfold Pres.idleLeaf at hb ⊢
      split
      · rename_i hp
        have := P.point_lt_base hp
        rw [fid h this]
        exact (hG.own a ha h hao).2 hp
      · rename_i hp
        simp only [hp] at hb
        exact absurd (P.botLeaves_lt hb) (lt_irrefl _)
    · rfl
  refine ⟨g, ⟨fun e he => ?_, fun b hb => ?_, fun b hb y hy => ?_⟩, by simp [g]⟩
  · obtain ⟨h1, h2⟩ := P.bot_edges e he
    rw [hlow _ h1, hlow _ h2]; exact fE e he
  · rcases List.mem_append.1 hb with hb | hb
    · rw [hlow _ hb]; exact (fL b hb).1
    · simp only [List.mem_singleton] at hb; subst hb; simp only [g, ite_true]; exact ha
  · rcases List.mem_append.1 hb with hb | hb
    · rw [hlow _ hb]
      exact (fL b hb).2 y ((botWith_den_low (P.botLeaves_lt hb)).1 hy)
    · simp only [List.mem_singleton] at hb; subst hb
      simp only [g, ite_true]
      obtain ⟨o, ho, hyo⟩ := hy
      rw [botWith_owner_idle] at ho
      cases ho
      exact ⟨h, hao, hyo⟩

/-- The environment binding `i` to the idle leaf of `h`. -/
def idleEnv (P : Pres) (i h : Nat) : Env := Function.update Env.empty i (some (P.idleLeaf h))

/-- **Possible no of a universal claim, by idle leaves** (resolved presentations): "every leaf
of `x` satisfies `ψ`", with `ψ` positive existential, can fail iff `ψ` fails for the idle leaf of
some holder below `x`. -/
theorem Claim.possNo_all (hs : P.struct = true) (hr : P.resolved = true) {i x : Nat} {ψ : Claim}
    (hψ : ψ.PosEx) :
    (∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty (.all i x ψ)) ↔
      ∃ h ∈ P.holdersBelow x, ¬ Claim.holds P (P.botWith h) (idleEnv P i h) ψ := by
  constructor
  · rintro ⟨G, hG, hn⟩
    simp only [Claim.holds, PF.holds, not_forall, exists_prop] at hn
    obtain ⟨a, ⟨ha, y, hy, o, ho, hyo⟩, hna⟩ := hn
    cases hy
    have hoH := (hG.own a ha o ho).1
    refine ⟨o, (P.mem_holdersBelow).2 ⟨hoH, hyo⟩, fun hψa => hna ?_⟩
    obtain ⟨g, hg, hga⟩ := leafMap_botWith hs hG ha ho
    have := holds_map_posEx (B := noBase) (B' := noBase) hg (botWith_edges o) (fun b _ => b.elim)
      ψ _ hψ hψa
    rw [idleEnv, Env.map_update, hga] at this
    simpa using this
  · rintro ⟨h, hh, hn⟩
    obtain ⟨hH, hxh⟩ := (P.mem_holdersBelow).1 hh
    refine ⟨_, botWith_completes hr hH, fun hall => hn (hall _ ⟨?_, x, rfl, h, ?_, hxh⟩)⟩
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact botWith_owner_idle h

end Idle

/-- **Possible no of a universal claim over the resolved alternatives** (any presentation of sound
structure). -/
theorem Claim.possNo_all_alts {P : Pres} (hs : P.struct = true) {i x : Nat} {ψ : Claim} (hψ : ψ.PosEx) :
    (∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty (.all i x ψ)) ↔
      ∃ A ∈ P.resolveAlts, ∃ h ∈ A.holdersBelow x, ¬ Claim.holds P (A.botWith h) (idleEnv A i h) ψ := by
  constructor
  · rintro ⟨G, hG, hn⟩
    obtain ⟨A, hA, hAG⟩ := (P.resolveAlts_exact hs G).1 hG
    have ht := P.resolveAlts_tree hA
    have hsA : A.struct = true := by rw [P.resolveAlts_struct hA]; exact hs
    obtain ⟨h, hh, hn'⟩ := (Claim.possNo_all hsA (P.resolveAlts_resolved hA) hψ).1
      ⟨G, hAG, fun h' => hn ((Claim.holds_tree ht _ _ _).1 h')⟩
    exact ⟨A, hA, h, hh, fun h' => hn' ((Claim.holds_tree ht _ _ _).2 h')⟩
  · rintro ⟨A, hA, h, hh, hn⟩
    have ht := P.resolveAlts_tree hA
    have hsA : A.struct = true := by rw [P.resolveAlts_struct hA]; exact hs
    obtain ⟨G, hG, hn'⟩ := (Claim.possNo_all hsA (P.resolveAlts_resolved hA) hψ).2
      ⟨h, hh, fun h' => hn ((Claim.holds_tree ht _ _ _).1 h')⟩
    exact ⟨G, (P.resolveAlts_exact hs G).2 ⟨A, hA, hG⟩, fun h' => hn' ((Claim.holds_tree ht _ _ _).2 h')⟩

/-! ## The exact procedure -/

/-- The classes of bodies the procedure decides. -/
inductive BodyClass where
  /-- positive existential -/
  | posEx
  /-- `all i x ψ` with `ψ` positive existential -/
  | universal
  deriving DecidableEq, Repr

/-- The class of a body, if it has one. -/
def Claim.bodyClass (φ : Claim) : Option BodyClass :=
  if φ.isPosEx then some .posEx
  else match φ with
    | .all _ _ ψ => if ψ.isPosEx then some .universal else none
    | _ => none

theorem Claim.bodyClass_cases {φ : Claim} (h : Claim.bodyClass φ ≠ none) :
    φ.PosEx ∨ (φ.isPosEx = false ∧ ∃ i x ψ, φ = .all i x ψ ∧ ψ.PosEx) := by
  unfold Claim.bodyClass at h
  split at h
  · rename_i hp; exact Or.inl ((PF.isPosEx_iff φ).1 hp)
  · rename_i hp
    simp only [Bool.not_eq_true] at hp
    split at h
    · rename_i i x ψ
      split at h
      · rename_i hψ; exact Or.inr ⟨hp, i, x, ψ, rfl, (PF.isPosEx_iff ψ).1 hψ⟩
      · exact absurd rfl h
    · exact absurd rfl h

theorem Claim.positive_of_bodyClass {φ : Claim} (h : Claim.bodyClass φ ≠ none) : φ.Positive := by
  rcases Claim.bodyClass_cases h with hp | ⟨-, i, x, ψ, rfl, hψ⟩
  · exact hp.positive
  · exact hψ.positive

/-- Possible yes: one evaluation at the top for a positive existential body; the top restricted to
the largest self-consistent set of holders for a universal body. -/
def Claim.possYesB (P : Pres) (φ : Claim) : Bool :=
  if φ.isPosEx then P.presOK && P.knownOK && Claim.eval P P.top Env.empty φ
  else match φ with
    | .all i x ψ => possYesAllB P i x ψ
    | _ => false

/-- Possible no: the bottoms of the resolved alternatives, with one idle leaf per holder below
the quantified holder for a universal body. -/
def Claim.possNoB (P : Pres) (φ : Claim) : Bool :=
  if φ.isPosEx then P.resolveAlts.any (fun A => !Claim.eval P A.bot Env.empty φ)
  else match φ with
    | .all i x ψ => P.resolveAlts.any (fun A => (A.holdersBelow x).any (fun h =>
        !Claim.eval P (A.botWith h) (idleEnv A i h) ψ))
    | _ => false

/-- Possible inapplicability: some presupposed holder lacks a leaf in the bottom of a resolved
alternative. -/
def Claim.possInapB (P : Pres) (xs : List Nat) : Bool :=
  xs.any (fun x => P.resolveAlts.any (fun A => !Claim.eval P A.bot Env.empty (PF.has x)))

theorem Claim.possYesB_iff (P : Pres) {φ : Claim} (hc : Claim.bodyClass φ ≠ none) :
    Claim.possYesB P φ = true ↔ ∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ := by
  rcases Claim.bodyClass_cases hc with hp | ⟨hnp, i, x, ψ, rfl, hψ⟩
  · have hpb : φ.isPosEx = true := (PF.isPosEx_iff φ).2 hp
    simp only [Claim.possYesB, hpb, ite_true]
    rw [possYes_posEx P hp]
    simp only [Bool.and_eq_true, Claim.eval_iff P P.top P.top_edges, and_assoc]
  · simp only [Claim.possYesB, hnp, Bool.false_eq_true, ite_false]
    exact possYesAllB_iff P i x ψ hψ

theorem Claim.possNoB_iff {P : Pres} (hs : P.struct = true) {φ : Claim} (hc : Claim.bodyClass φ ≠ none) :
    Claim.possNoB P φ = true ↔ ∃ G, P.Completes G ∧ ¬ Claim.holds P G Env.empty φ := by
  rcases Claim.bodyClass_cases hc with hp | ⟨hnp, i, x, ψ, rfl, hψ⟩
  · have hpb : φ.isPosEx = true := (PF.isPosEx_iff φ).2 hp
    simp only [Claim.possNoB, hpb, ite_true, List.any_eq_true, Bool.not_eq_true']
    rw [Claim.possNo_alts hs hp]
    refine exists_congr (fun A => and_congr Iff.rfl ?_)
    rw [← Bool.not_eq_true, Claim.eval_iff P A.bot A.bot_edges]
  · simp only [Claim.possNoB, hnp, Bool.false_eq_true, ite_false, List.any_eq_true, Bool.not_eq_true']
    rw [Claim.possNo_all_alts hs hψ]
    refine exists_congr (fun A => and_congr Iff.rfl (exists_congr (fun h => and_congr Iff.rfl ?_)))
    rw [← Bool.not_eq_true, Claim.eval_iff P (A.botWith h) (botWith_edges h)]

theorem Claim.possInapB_iff {P : Pres} (hs : P.struct = true) (xs : List Nat) :
    Claim.possInapB P xs = true ↔ ∃ x ∈ xs, ∃ G, P.Completes G ∧ ¬ ∃ a, leafOf P G some x a := by
  simp only [Claim.possInapB, List.any_eq_true, Bool.not_eq_true']
  refine exists_congr (fun x => and_congr Iff.rfl ?_)
  have hx := Claim.possNo_alts hs (φ := PF.has x) trivial
  simp only [Claim.holds, holds_has] at hx
  rw [hx]
  refine exists_congr (fun A => and_congr Iff.rfl ?_)
  rw [← Bool.not_eq_true, Claim.eval_iff P A.bot A.bot_edges, Claim.holds, holds_has]

/-- **The exact procedure for leaf questions** presupposing that the listed holders have
leaves.  It refuses malformed declarations, undeclared names and unbound variables, and bodies
outside its two classes; otherwise it returns the verdict. -/
def Claim.ask (P : Pres) (xs : List Nat) (φ : Claim) : Cascade.Outcome :=
  if !P.wellDeclared then .unsupported (.malformed Pres.msgMalformed)
  else if !(xs ++ φ.names).all (fun x => decide (x ∈ P.refs)) then
    .unsupported (.outOfScope "a presupposed holder, quantified holder or route endpoint is not a declared referent")
  else if !φ.free.isEmpty then .unsupported (.outOfScope "a leafOf variable is unbound")
  else match Claim.bodyClass φ with
    | none => .unsupported (.unsupportedQuestion
        "the body is neither positive existential nor a universal claim over a positive existential matrix")
    | some _ =>
      .verdict (Cascade.Verdict.ofPoss ⟨Claim.possYesB (P.settle xs) φ, Claim.possNoB (P.settle xs) φ,
        Claim.possInapB P xs⟩)

/-- The procedure on the standard question of a claim. -/
def Claim.askStd (P : Pres) (φ : Claim) : Cascade.Outcome := Claim.ask P φ.holderNames φ

/-- **The procedure is exact**: every verdict it returns is the semantic verdict of the presupposing
question over the completions. -/
theorem Claim.ask_eq {P : Pres} {xs : List Nat} {φ : Claim} {v : Cascade.Verdict}
    (h : Claim.ask P xs φ = .verdict v) : v = (PQ.presupposing xs φ).verdict P := by
  unfold Claim.ask at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  split at h; · cases h
  rename_i hn
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at hn
  split at h; · cases h
  split at h
  · cases h
  · rename_i c hc
    simp only [Cascade.Outcome.verdict.injEq] at h
    subst h
    have hs := P.wellDeclared_struct hw
    have hcn : Claim.bodyClass φ ≠ none := by rw [hc]; simp
    have hxs : ∀ x ∈ xs, x ∈ P.refs := fun x hx => hn x (List.mem_append_left _ hx)
    symm
    apply PQ.verdict_eq_ofPoss
    · rw [Claim.possYesB_iff _ hcn, presupposing_yes_iff φ hxs]
      simp only [Claim.holds_settle]
    · rw [Claim.possNoB_iff (by rw [settle_struct]; exact hs) hcn, presupposing_no_iff φ hxs]
      simp only [Claim.holds_settle]
    · rw [Claim.possInapB_iff hs, presupposing_inapplicable_possible_iff]

/-- The procedure on the standard question is exact. -/
theorem Claim.askStd_eq {P : Pres} {φ : Claim} {v : Cascade.Verdict}
    (h : Claim.askStd P φ = .verdict v) : v = (PQ.std φ).verdict P :=
  Claim.ask_eq h

/-- **Within its class the procedure answers.** -/
theorem Claim.ask_answers {P : Pres} {xs : List Nat} {φ : Claim} (hw : P.wellDeclared = true)
    (hn : ∀ x ∈ xs ++ φ.names, x ∈ P.refs) (hf : φ.free = []) (hc : Claim.bodyClass φ ≠ none) :
    ∃ v, Claim.ask P xs φ = .verdict v := by
  unfold Claim.ask
  have hn' : (xs ++ φ.names).all (fun x => decide (x ∈ P.refs)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact hn
  simp only [hw, hn', hf, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil]
  cases h : Claim.bodyClass φ with
  | none => exact absurd h hc
  | some c => exact ⟨_, rfl⟩

/-- **Outside its class the procedure refuses**: it never answers a body that is neither positive
existential nor a universal claim over a positive existential matrix. -/
theorem Claim.ask_refuses_unsupported {P : Pres} {xs : List Nat} {φ : Claim}
    (hc : Claim.bodyClass φ = none) (v : Cascade.Verdict) : Claim.ask P xs φ ≠ .verdict v := by
  unfold Claim.ask
  split; · simp
  split; · simp
  split; · simp
  rw [hc]; simp

/-! ## Conservativity over Boolean questions -/

/-- An atom of the Boolean question language, as a leaf claim: routes and existence natively,
free atoms as base atoms. -/
def ofAtom : Atom → PF Atom
  | .route S T ℓ => .reach (.names S) (.names T) ℓ
  | .ex x => PF.has x
  | .attr a b => .base (.attr a b)
  | .mem b t => .base (.mem b t)
  | .prop k => .base (.prop k)
  | .slot n args c => .base (.slot n args c)

/-- **The embedding of Boolean questions into leaf questions.** -/
def ofLf : Lf → PF Atom
  | .tt => .tt
  | .ff => .ff
  | .atom a => ofAtom a
  | .not p => .not (ofLf p)
  | .and p q => .and (ofLf p) (ofLf q)
  | .or p q => .or (ofLf p) (ofLf q)

theorem holds_ofAtom (P : Pres) (G : Comp) (v : Val) (ρ : Env) (a : Atom) :
    PF.holds P G some (P.AHolds G v) ρ (ofAtom a) ↔ P.AHolds G v a := by
  cases a with
  | route S T ℓ => rw [ofAtom, holds_reach_names]; rfl
  | ex x =>
    rw [ofAtom, holds_has]
    simp only [leafOf, Pres.AHolds, Pres.Exists, Option.some.injEq, exists_eq_left']
  | attr _ _ => rfl
  | mem _ _ => rfl
  | prop _ => rfl
  | slot _ _ _ => rfl

/-- **The embedding preserves meaning** in every situation. -/
theorem holds_ofLf (P : Pres) (G : Comp) (v : Val) (ρ : Env) :
    ∀ φ : Lf, PF.holds P G some (P.AHolds G v) ρ (ofLf φ) ↔ φ.holds P G v
  | .tt => Iff.rfl
  | .ff => Iff.rfl
  | .atom a => holds_ofAtom P G v ρ a
  | .not p => not_congr (holds_ofLf P G v ρ p)
  | .and p q => and_congr (holds_ofLf P G v ρ p) (holds_ofLf P G v ρ q)
  | .or p q => or_congr (holds_ofLf P G v ρ p) (holds_ofLf P G v ρ q)

/-- `a` is a possible answer of a leaf question over Boolean atoms: some completion and some
valuation of the free atoms give it. -/
def LPossible (P : Pres) (q : PQ Atom) (a : Cascade.Ans) : Prop :=
  ∃ G v, P.Completes G ∧ q.answer P G some (P.AHolds G v) = a

open Classical in
/-- The semantic verdict of a leaf question over Boolean atoms. -/
noncomputable def lVerdict (P : Pres) (q : PQ Atom) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss ⟨decide (LPossible P q .yes), decide (LPossible P q .no),
    decide (LPossible P q .inapplicable)⟩

/-- **Conservativity.** A Boolean question, asked as a leaf question, has the same
verdict over the same family of situations. -/
theorem lVerdict_ofLf (P : Pres) (pre body : Lf) :
    lVerdict P ⟨ofLf pre, ofLf body⟩ = P.qVerdict pre body := by
  have hans : ∀ G v, PQ.answer P G some (P.AHolds G v) ⟨ofLf pre, ofLf body⟩ = P.qAns G v pre body := by
    intro G v
    unfold PQ.answer Pres.qAns
    have e1 := holds_ofLf P G v Env.empty pre
    have e2 := holds_ofLf P G v Env.empty body
    split_ifs <;> simp_all
  have e : ∀ a, LPossible P ⟨ofLf pre, ofLf body⟩ a = P.QPossible pre body a := by
    intro a; apply propext; simp only [LPossible, Pres.QPossible, hans]
  unfold lVerdict Pres.qVerdict
  rw [e .yes, e .no, e .inapplicable]

/-- The exact procedure for Boolean questions (`Form.Pres.askQ`) returns the verdict of the embedded leaf
question. -/
theorem askQ_eq_lVerdict {P : Pres} (hw : P.wellDeclared = true) {pre body : Lf}
    (hp : P.namesDeclared pre = true) (hb : P.namesDeclared body = true) :
    P.askQ pre body = some (lVerdict P ⟨ofLf pre, ofLf body⟩) := by
  rw [lVerdict_ofLf]; exact P.askQ_eq hw hp hb

end LeafClaim
end Form
