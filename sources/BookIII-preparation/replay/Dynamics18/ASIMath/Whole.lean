import ASIMath.Move

/-!
# ASIMath.Whole — joint formation and re-completion of an organized present (kernel)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).  **Literal relocation** of §1–§2 of
`ASI.R13` (historical source `inputs/historical/R13/ASI_Math.lean`, SHA-256 `cd11ee0364e49a5ebcd0b755ea9ee7743029882236eb8e845b7155b20703ab41`, lines 49–282:
`Whole/Cx/Formed/Realizable/Det/BalDet`, `Edit`, `framed_response`, `stay_iff`, `completion_moves`,
the one-site embedding `Whole.pres`, `onesite_stable_iff`, `editMv`, `edit_of_tr`, `chain_iff`).
Changes from the source text: namespace (`ASI.R13` → `ASIMath`), `open ASI.R11` → `open ASIMath.Move`,
and the one qualified reference `ASI.R11.Realizable` → `ASIMath.Move.Realizable`.  The two
interpretations of R13 (§3 C24 bearing, §4 C27 thermal; they import the V1 C24/C27 views) are NOT
relocated; their results are qualified, not carried (see COVERAGE_AND_DISPOSITION.md).

R13's own standing carries over unchanged: static compatible presents; integer-valued witnesses in the
interpretations; no motion, equilibration, duration or continuous trajectory; the installed data are
*selected* borne coordinates (not a theorem that geometry or exogenous references are intrinsic
state); generic balance/locality and recursive interface sufficiency are not established.
-/

set_option autoImplicit false

namespace ASIMath

open ASIMath.Move

/-! ## 1. Formation law, edits, and the stay/move dichotomy -/

/-- A formation law.  Members are `M` (those with `act` are the whole's members); each member carries
a datum in `D`, of which `bd` is the part the balance reads (balance-bearing geometry).  `law d σ v`:
a member with datum `d` may respond with `v` at the shared assignment `σ`.  `bal x bs r`: the
responses `r` satisfy the joint balance for exogenous reference `x` and balance-bearing data `bs`. -/
structure Whole where
  M : Type
  D : Type
  BD : Type
  X : Type
  S : Type
  V : Type
  act : M → Prop
  bd : D → BD
  law : D → S → V → Prop
  bal : X → (M → BD) → (M → V) → Prop

/-- A context: the installed datum of every member, and the exogenous reference. -/
structure Cx (W : Whole) where
  dat : W.M → W.D
  exo : W.X

namespace Whole
variable (W : Whole)

/-- The balance of a context. -/
def Bal (c : Cx W) (r : W.M → W.V) : Prop := W.bal c.exo (fun m => W.bd (c.dat m)) r

/-- **Formation.**  Every member's law holds at the *same* shared assignment `σ`, and the responses
balance.  Neither conjunct alone forms a whole. -/
def Formed (c : Cx W) (σ : W.S) (r : W.M → W.V) : Prop :=
  (∀ m, W.act m → W.law (c.dat m) σ (r m)) ∧ W.Bal c r

/-- Some completion (shared assignment and responses) exists.  Existence, uniqueness and the value of
a selected property are separate statements. -/
def Realizable (c : Cx W) : Prop := ∃ σ r, W.Formed c σ r

/-- The law of a datum is *determined* at `σ`: at most one response. -/
def Det (d : W.D) (σ : W.S) : Prop := ∀ v v', W.law d σ v → W.law d σ v' → v = v'

/-- The balance *determines member `j`'s response from the others'*. -/
def BalDet (j : W.M) : Prop :=
  ∀ x bs r r', W.bal x bs r → W.bal x bs r' → (∀ m, W.act m → m ≠ j → r m = r' m) → r j = r' j

end Whole

/-- **A member/context edit with footprint `T`.**  Members outside `T` keep their datum (identity and
installed law framed); members inside keep the balance-bearing geometry (an edit of law parameters
only — a relocation would change the balance and is outside this family); the exogenous reference is
kept. -/
structure Edit (W : Whole) (T : W.M → Prop) (c c' : Cx W) : Prop where
  frame : ∀ m, ¬ T m → c'.dat m = c.dat m
  geom : ∀ m, T m → W.bd (c'.dat m) = W.bd (c.dat m)
  exo : c'.exo = c.exo

/-- An edit that keeps balance-bearing data and the exogenous reference keeps the balance relation. -/
theorem Edit.bal_iff {W : Whole} {T : W.M → Prop} {c c' : Cx W} (e : Edit W T c c')
    (r : W.M → W.V) : W.Bal c' r ↔ W.Bal c r := by
  have h : (fun m => W.bd (c'.dat m)) = (fun m => W.bd (c.dat m)) := by
    funext m
    by_cases hm : T m
    · exact e.geom m hm
    · rw [e.frame m hm]
  unfold Whole.Bal
  rw [e.exo, h]

/-- **Framing of a response (sufficient direction).**  Keep the shared assignment.  A member outside
the footprint, whose law is determined at `σ`, then keeps its response.  Identity and installed law
alone do not frame the response: the shared assignment must be kept. -/
theorem framed_response {W : Whole} {T : W.M → Prop} {c c' : Cx W} (e : Edit W T c c')
    {σ σ' : W.S} {r r' : W.M → W.V} (h : W.Formed c σ r) (h' : W.Formed c' σ' r')
    (hs : σ' = σ) {m : W.M} (hm : W.act m) (hT : ¬ T m) (hd : W.Det (c.dat m) σ) :
    r' m = r m := by
  subst hs
  have l' := h'.1 m hm
  rw [e.frame m hT] at l'
  exact hd _ _ l' (h.1 m hm)

/-- **Why an unchanged member can acquire a different response.**  If a framed, determined member's
response differs between a present and a re-completion, the shared assignment differs. -/
theorem response_change_forces_motion {W : Whole} {T : W.M → Prop} {c c' : Cx W}
    (e : Edit W T c c') {σ σ' : W.S} {r r' : W.M → W.V} (h : W.Formed c σ r)
    (h' : W.Formed c' σ' r') {m : W.M} (hm : W.act m) (hT : ¬ T m)
    (hd : W.Det (c.dat m) σ) (hne : r' m ≠ r m) : σ' ≠ σ :=
  fun hs => hne (framed_response e h h' hs hm hT hd)

/-- **The stay/move dichotomy.**  Let `(σ, r)` form `c`, and let `c'` edit only member `j`.  Suppose
every other member's law is determined at `σ` and the balance determines `j`'s response from the
others.  Then the *same* shared assignment completes `c'` exactly when `j`'s new law accepts `j`'s old
response at `σ`.  The "only if" direction is where the global balance does its work. -/
theorem stay_iff {W : Whole} {j : W.M} {c c' : Cx W} (e : Edit W (fun m => m = j) c c')
    {σ : W.S} {r : W.M → W.V} (h : W.Formed c σ r) (hj : W.act j)
    (hdet : ∀ m, W.act m → m ≠ j → W.Det (c.dat m) σ) (hb : W.BalDet j) :
    (∃ r', W.Formed c' σ r') ↔ W.law (c'.dat j) σ (r j) := by
  constructor
  · rintro ⟨r', h'⟩
    have hrest : ∀ m, W.act m → m ≠ j → r m = r' m := fun m hm hmj =>
      (framed_response e h h' rfl hm hmj (hdet m hm hmj)).symm
    have hbc : W.Bal c r' := (e.bal_iff r').1 h'.2
    have hjj : r j = r' j := hb c.exo (fun m => W.bd (c.dat m)) r r' h.2 hbc hrest
    have hl := h'.1 j hj
    rw [← hjj] at hl
    exact hl
  · intro hl
    refine ⟨r, ?_, (e.bal_iff r).2 h.2⟩
    intro m hm
    by_cases hmj : m = j
    · subst hmj
      exact hl
    · rw [e.frame m hmj]
      exact h.1 m hm

/-- **Forced motion.**  If the edited law rejects the old response at the old assignment, no
completion keeps the assignment: every completion of the edited whole has a different `σ`. -/
theorem completion_moves {W : Whole} {j : W.M} {c c' : Cx W} (e : Edit W (fun m => m = j) c c')
    {σ : W.S} {r : W.M → W.V} (h : W.Formed c σ r) (hj : W.act j)
    (hdet : ∀ m, W.act m → m ≠ j → W.Det (c.dat m) σ) (hb : W.BalDet j)
    (hrej : ¬ W.law (c'.dat j) σ (r j)) :
    ∀ σ' r', W.Formed c' σ' r' → σ' ≠ σ := by
  intro σ' r' h' hs
  subst hs
  exact hrej ((stay_iff e h hj hdet hb).1 ⟨r', h'⟩)

/-- The re-completion relation between presents of two contexts: both are formed.  By itself it is a
compatible pair, not an explanation (`stay_iff`, `completion_moves` supply the explanation). -/
def Whole.Step (W : Whole) (c c' : Cx W) (p p' : W.S × (W.M → W.V)) : Prop :=
  W.Formed c p.1 p.2 ∧ W.Formed c' p'.1 p'.2

/-! ## 2. Embedding in R11: borne = installed data, re-formed = `(σ, r)`; edits are R11 moves -/

/-- Organization system of a whole: one organization per exogenous reference; every identity is a
member of one site (the locality contract is satisfied *only* at this granularity). -/
abbrev Whole.os (W : Whole) : OrgSys W.M Unit where
  O := W.X
  gph := fun _ => ⟨fun _ => True, fun _ _ => True, fun _ _ _ => True.intro⟩

/-- The borne coordinate of a member is its installed datum. -/
abbrev Whole.St (W : Whole) : W.M → Type := fun _ => W.D

/-- The context of a borne condition. -/
def Whole.cx (W : Whole) (G : W.X) (a : Asg W.St (W.os.mem G)) : Cx W :=
  ⟨fun m => a m True.intro, G⟩

/-- **The whole as an R11 `Pres`.**  Re-formed part: `(σ, r)`.  Valid: `Formed`.  The only site is
the whole itself, whose descriptor is the exogenous reference. -/
def Whole.pres (W : Whole) : Pres W.os W.St where
  Op := fun _ => W.S × (W.M → W.V)
  valid := fun G a x => W.Formed (W.cx G a) x.1 x.2
  Dsc := W.X
  sdesc := fun G _ => G
  ok := fun G _ a => ∃ x : W.S × (W.M → W.V), W.Formed (W.cx G a) x.1 x.2
  real_iff := fun G a => ⟨fun h _ => h, fun h => h ()⟩
  ok_local := by
    intro G H s a a' hd _ ha
    have hGH : G = H := hd
    subst hGH
    have haa : a = a' := by
      funext b hb
      exact ha b hb hb True.intro
    subst haa
    exact Iff.rfl

/-- **Exposure of the hidden global compatibility.**  In the one-site `Pres` of a whole, the site is
stable between two borne conditions only if nothing at all changed (same exogenous reference, same
installed data): R11's locality/revalidation gives no incremental saving for a jointly constituted
whole.  The content of re-validation is the formation law itself (`stay_iff`). -/
theorem onesite_stable_iff (W : Whole) {G H : W.X} {a : Asg W.St (W.os.mem G)}
    {a' : Asg W.St (W.os.mem H)} (s : Unit) :
    Stable W.pres a a' s ↔ G = H ∧ ∀ b hG hH, a b hG = a' b hH := by
  constructor
  · rintro ⟨hd, _, ha⟩
    exact ⟨hd, fun b hG hH => ha b hG hH True.intro⟩
  · rintro ⟨hd, ha⟩
    exact ⟨hd, fun _ => Iff.rfl, fun b hG hH _ => ha b hG hH⟩

/-- A datum edit of member `j` as an R11 move within one organization: `j` changes by the relation `E`
(supplied operation semantics), every other member is framed. -/
def Whole.editMv (W : Whole) (G : W.X) (j : W.M) (E : W.D → W.D → Prop) : Mv W.os W.St G G :=
  ⟨fun b x y => (b = j → E x y) ∧ (b ≠ j → y = x), fun _ _ => True⟩

/-- Introduction of the R11 transport of a datum edit. -/
theorem Whole.tr_editMv {W : Whole} {G : W.X} {j : W.M} {E : W.D → W.D → Prop}
    {a a' : W.M → W.D} (hf : ∀ m, m ≠ j → a' m = a m) (he : E (a j) (a' j)) :
    Tr (W.editMv G j E) (fun m _ => a m) (fun m _ => a' m) := by
  refine ⟨fun b _ _ => ⟨fun hb => ?_, hf b⟩, fun b _ hn => absurd True.intro hn⟩
  subst hb
  exact he

/-- Every R11 transport of a datum edit (with geometry kept) is an `Edit` of the contexts. -/
theorem Whole.edit_of_tr {W : Whole} {G : W.X} {j : W.M} {E : W.D → W.D → Prop}
    (hg : ∀ x y, E x y → W.bd y = W.bd x) {a a' : Asg W.St (W.os.mem G)}
    (t : Tr (W.editMv G j E) a a') : Edit W (fun m => m = j) (W.cx G a) (W.cx G a') :=
  ⟨fun m hm => (t.1 m True.intro True.intro).2 hm,
   fun m hm => by
     have hm' : m = j := hm
     subst hm'
     exact hg _ _ ((t.1 m True.intro True.intro).1 rfl),
   rfl⟩

/-- **Composition through one valid shared intermediate present** (R11 `seq_pstep_iff`, reused, not
rediscovered): two successive re-completions exist iff both end presents are valid and some
intermediate borne condition is realizable and linked by both transports. -/
theorem Whole.chain_iff (W : Whole) {G : W.X} {j₁ j₂ : W.M} {E₁ E₂ : W.D → W.D → Prop}
    (a : Asg W.St (W.os.mem G)) (x : W.S × (W.M → W.V)) (a'' : Asg W.St (W.os.mem G))
    (x'' : W.S × (W.M → W.V)) :
    (∃ a' x', PStep W.pres (W.editMv G j₁ E₁) a x a' x' ∧
        PStep W.pres (W.editMv G j₂ E₂) a' x' a'' x'') ↔
      W.pres.valid G a x ∧ W.pres.valid G a'' x'' ∧
        ∃ a' : Asg W.St (W.os.mem G), Tr (W.editMv G j₁ E₁) a a' ∧ Tr (W.editMv G j₂ E₂) a' a'' ∧
          ASIMath.Move.Realizable W.pres G a' :=
  seq_pstep_iff W.pres (W.editMv G j₁ E₁) (W.editMv G j₂ E₂) a x a'' x''

/-- The end-to-end borne change of a chain is R11's bearerwise composite with its side condition
(R11 `tr_seq_iff`). -/
theorem Whole.chain_composite (W : Whole) {G : W.X} {j₁ j₂ : W.M} {E₁ E₂ : W.D → W.D → Prop}
    {a a' a'' : Asg W.St (W.os.mem G)} (t₁ : Tr (W.editMv G j₁ E₁) a a')
    (t₂ : Tr (W.editMv G j₂ E₂) a' a'') :
    Tr ((W.editMv G j₁ E₁).comp (W.editMv G j₂ E₂)) a a'' ∧ Side (W.editMv G j₁ E₁) G a :=
  (tr_seq_iff (W.editMv G j₁ E₁) (W.editMv G j₂ E₂) a a'').1 ⟨a', t₁, t₂⟩

/-- **Forced motion at the R11 step.**  An R11 `PStep` through a datum edit of member `j` (balance
geometry kept) from a present whose other members' laws are determined at its shared assignment, with
the balance determining `j`'s response: if the edited law rejects `j`'s old response at the old
assignment, the re-formed shared assignment differs.  This ties the explanation of changed responses to
the same `PStep`/`Tr` operation that composes in chains. -/
theorem Whole.pstep_shared_moves {W : Whole} {G : W.X} {j : W.M} {E : W.D → W.D → Prop}
    (hg : ∀ x y, E x y → W.bd y = W.bd x) {a a' : Asg W.St (W.os.mem G)}
    {x x' : W.S × (W.M → W.V)} (hp : PStep W.pres (W.editMv G j E) a x a' x') (hj : W.act j)
    (hdet : ∀ m, W.act m → m ≠ j → W.Det (a m True.intro) x.1) (hb : W.BalDet j)
    (hrej : ¬ W.law (a' j True.intro) x.1 (x.2 j)) : x'.1 ≠ x.1 := by
  obtain ⟨v0, t, v1⟩ := hp
  exact completion_moves (Whole.edit_of_tr hg t) v0 hj hdet hb hrej x'.1 x'.2 v1


end ASIMath
