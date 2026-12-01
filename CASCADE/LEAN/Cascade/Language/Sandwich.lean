import Cascade.Language.Routes
import Form.Check

/-!
# Cascade.Language.Sandwich — both halves of the sandwich as extremal decision

`Cascade.Language.Routes` reads completions as interpretations of the completion signature and shows
that every completion maps into the top completion by a homomorphism (`toTopHom`).  Here the map of the
bottom completion into a completion, constructed inside the proof of `Form.Pres.bot_ans`, is exposed as a
**homomorphism of interpretations** (`botHom`), for every completion of a presentation with sound
declared containment whose known connections are resolved — exactly the hypotheses of `bot_ans`.  It
carries the unary referent symbols: a bottom leaf of a holder goes to a chosen leaf of that holder, and
the leaves of every declared whole come along by transitivity of declared containment.

* With both maps, the completions of such a presentation form a family with a bottom and a top in the
  sense of `Cascade.Language.extremal_decision` (`completions`, `bot_mem`, `top_mem`), and both halves of
  the sandwich are one instance of it (`sandwich`): a route question holds in every completion iff it
  holds in the bottom, and in some completion iff it holds in the top.  `possNo_iff_of_hom` is the lower
  half (the statement of `Form.Pres.possNo_iff`), and `route_verdict` the verdict of the route question
  from the two evaluations (`Cascade.Language.extremal_verdict`).
* **Sound containment is a well-formedness condition** (`Form.Pres.struct_iff`): it holds exactly when
  the declared whole of every declared referent is itself declared — in particular for every
  presentation that mentions only declared referents (`Form.Pres.struct_of_mentionsOK`), as
  `Form.Pres.ask` requires.  Then the ancestor walk, computed with fuel `refs.length`, lists every
  declared whole however far up (`Form.Pres.mem_ups_iff_ancestor`), and containment is transitive.
* **The transfer needs it** (`NonTransitive`).  When a declared chain of wholes passes through
  undeclared numbers, the fuel bound stops the walk short of a declared whole
  (`NonTransitive.undeclared_whole`, `NonTransitive.whole_beyond_fuel`), and containment computed
  this way is not transitive (`NonTransitive.not_transitive`).  Then a resolved presentation has a
  completion with no route where the bottom has one, so no homomorphism of the bottom into that
  completion exists and the lower half fails (`NonTransitive.possNo_fails`).  The countermodel shows
  what the transfer uses, on declarations that `Form.Pres.ask` declines as malformed
  (`NonTransitive.declined`); it is not a limit of the sandwich on well-formed presentations.  The
  transfer from the bottom uses sound containment only (`ans_of_ans_bot_struct`); resolution of the
  known connections is what makes the bottom a completion.
-/

namespace Cascade.Language.Completions
open Form Form.Pres

section
variable {P : Pres} {G : Comp}

/-! ## The map of the bottom into a completion -/

/-- A chosen realization in `G` of the `i`-th known connection. -/
noncomputable def knownReal (hG : P.Completes G) (i : Nat) : Edge :=
  if hi : i < P.known.length then Classical.choose (hG.kn _ (P.kE_mem hi)) else (0, 0)

theorem knownReal_spec (hG : P.Completes G) {i : Nat} (hi : i < P.known.length) :
    knownReal hG i ∈ G.E ∧ P.den G (P.kE i).1 (knownReal hG i).1 ∧
      P.den G (P.kE i).2 (knownReal hG i).2 := by
  unfold knownReal; rw [dite_eq_left hi]
  exact Classical.choose_spec (hG.kn _ (P.kE_mem hi))

/-- A chosen leaf in `G` of a settled holder. -/
noncomputable def coreReal (hG : P.Completes G) (h : Nat) : Nat :=
  if hh : h ∈ P.coreHolders then
    Classical.choose (hG.pres h (P.mem_refs_of_isHolder ((P.mem_coreHolders).1 hh).1)
      ((P.mem_coreHolders).1 hh).2)
  else 0

theorem coreReal_spec (hG : P.Completes G) {h : Nat} (hh : h ∈ P.coreHolders) :
    coreReal hG h ∈ G.leaves ∧ P.den G h (coreReal hG h) := by
  unfold coreReal; rw [dite_eq_left hh]
  exact Classical.choose_spec (hG.pres h (P.mem_refs_of_isHolder ((P.mem_coreHolders).1 hh).1)
      ((P.mem_coreHolders).1 hh).2)

/-- **The map of the bottom into a completion**: a point is sent to itself, an attachment leaf of the
`i`-th known connection to an endpoint of its chosen realization, a core leaf of a holder to a chosen
leaf of that holder. -/
noncomputable def botMap (hG : P.Completes G) (a : Nat) : Nat :=
  if a < P.base then a
  else if a < P.base + 2 * P.known.length then
    (if (a - P.base) % 2 = 0 then (knownReal hG ((a - P.base) / 2)).1
     else (knownReal hG ((a - P.base) / 2)).2)
  else coreReal hG (a - P.base - 2 * P.known.length)

theorem botMap_src (hs : P.struct = true) (hG : P.Completes G) {i : Nat}
    (hi : i < P.known.length) : botMap hG (P.srcLeaf i) = (knownReal hG i).1 := by
  obtain ⟨hgE, hd1, _⟩ := knownReal_spec hG hi
  unfold srcLeaf
  split
  · rename_i hp
    simp only [botMap, P.point_lt_base hp, ite_true]
    exact (P.point_leaf hs hG hp (hG.edges _ hgE).1 hd1).symm
  · have h1 : ¬ P.base + 2 * i < P.base := by omega
    have h2 : P.base + 2 * i < P.base + 2 * P.known.length := by omega
    have h3 : (P.base + 2 * i - P.base) % 2 = 0 := by omega
    have h4 : (P.base + 2 * i - P.base) / 2 = i := by omega
    simp only [botMap, h1, h2, h3, h4, ite_false, ite_true]

theorem botMap_dst (hs : P.struct = true) (hG : P.Completes G) {i : Nat}
    (hi : i < P.known.length) : botMap hG (P.dstLeaf i) = (knownReal hG i).2 := by
  obtain ⟨hgE, _, hd2⟩ := knownReal_spec hG hi
  unfold dstLeaf
  split
  · rename_i hp
    simp only [botMap, P.point_lt_base hp, ite_true]
    exact (P.point_leaf hs hG hp (hG.edges _ hgE).2 hd2).symm
  · have h1 : ¬ P.base + 2 * i + 1 < P.base := by omega
    have h2 : P.base + 2 * i + 1 < P.base + 2 * P.known.length := by omega
    have h3 : ¬ (P.base + 2 * i + 1 - P.base) % 2 = 0 := by omega
    have h4 : (P.base + 2 * i + 1 - P.base) / 2 = i := by omega
    simp only [botMap, h1, h2, h3, h4, ite_false, ite_true]

theorem botMap_core (hs : P.struct = true) (hG : P.Completes G) {h : Nat}
    (hh : h ∈ P.coreHolders) : botMap hG (P.core h) = coreReal hG h := by
  obtain ⟨hcl, hcd⟩ := coreReal_spec hG hh
  unfold core
  split
  · rename_i hp
    simp only [botMap, P.point_lt_base hp, ite_true]
    exact (P.point_leaf hs hG hp hcl hcd).symm
  · have h1 : ¬ P.base + 2 * P.known.length + h < P.base := by omega
    have h2 : ¬ P.base + 2 * P.known.length + h < P.base + 2 * P.known.length := by omega
    have h3 : P.base + 2 * P.known.length + h - P.base - 2 * P.known.length = h := by omega
    simp only [botMap, h1, h2, h3, ite_false]

/-- Bottom leaves go to leaves, and the leaves of every referent to leaves of that referent. -/
theorem botMap_den (hs : P.struct = true) (hG : P.Completes G) {a : Nat} (ha : a ∈ P.botLeaves) :
    botMap hG a ∈ G.leaves ∧ ∀ z, P.den P.bot z a → P.den G z (botMap hG a) := by
  rcases (P.mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
  · obtain ⟨hgE, hd1, _⟩ := knownReal_spec hG hi
    rw [botMap_src hs hG hi]
    refine ⟨(hG.edges _ hgE).1, fun z ⟨o, ho, hzo⟩ => ?_⟩
    change P.botOwner (P.srcLeaf i) = some o at ho
    rw [P.botOwner_src hi, Option.some.injEq] at ho; subst ho
    exact P.den_up hs hG (hG.edges _ hgE).1 hd1 hzo
  · obtain ⟨hgE, _, hd2⟩ := knownReal_spec hG hi
    rw [botMap_dst hs hG hi]
    refine ⟨(hG.edges _ hgE).2, fun z ⟨o, ho, hzo⟩ => ?_⟩
    change P.botOwner (P.dstLeaf i) = some o at ho
    rw [P.botOwner_dst hi, Option.some.injEq] at ho; subst ho
    exact P.den_up hs hG (hG.edges _ hgE).2 hd2 hzo
  · obtain ⟨hcl, hcd⟩ := coreReal_spec hG hh
    rw [botMap_core hs hG hh]
    refine ⟨hcl, fun z ⟨o, ho, hzo⟩ => ?_⟩
    change P.botOwner (P.core h) = some o at ho
    rw [P.botOwner_core hh, Option.some.injEq] at ho; subst ho
    exact P.den_up hs hG hcl hcd hzo

theorem botMap_edge (hs : P.struct = true) (hG : P.Completes G) {e : Edge} (he : e ∈ P.botE) :
    (botMap hG e.1, botMap hG e.2) ∈ G.E := by
  simp only [botE, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  simp only
  rw [botMap_src hs hG hi, botMap_dst hs hG hi]; exact (knownReal_spec hG hi).1

/-- **The bottom maps into every completion by a homomorphism of interpretations** (sound
containment, resolved known connections: the hypotheses of `Form.Pres.bot_ans`). -/
noncomputable def botHom (hs : P.struct = true) (hG : P.Completes G) :
    Hom (compInterp P P.bot) (compInterp P G) where
  toFun := botMap hG
  dom _ a ha := (botMap_den hs hG ha).1
  const _ _ h := by cases h
  holds r es h := by
    match r, es, h with
    | .edge, [a, b], h => exact botMap_edge hs hG (e := (a, b)) h
    | .den x, [a], ⟨ha, hd⟩ => exact ⟨(botMap_den hs hG ha).1, (botMap_den hs hG ha).2 x hd⟩

/-- A route in the bottom is a route in every completion: preservation of the route sentence along
`botHom` (the statement of `Form.Pres.bot_ans`). -/
theorem ans_of_ans_bot (hs : P.struct = true) (hr : P.resolved = true) (hG : P.Completes G)
    {S T : List ℕ} {ℓ : ℕ} (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ := by
  rw [ans_iff_sat hG]
  exact (botHom hs hG).sentence_of_posEx (routeFml_posEx S T ℓ)
    ((ans_iff_sat (P.bot_completes hr) S T ℓ).1 h)

/-- **The transfer from the bottom needs only sound containment**: the bottom structure maps into
every completion whether or not the known connections are resolved; resolution is what makes the
bottom itself a completion (`Form.Pres.bot_completes`). -/
theorem ans_of_ans_bot_struct (hs : P.struct = true) (hG : P.Completes G) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ := by
  unfold Pres.Ans at h ⊢
  have h' := (RouteP.restrict (E := P.bot.E) (L := P.botLeaves) P.bot_edges).1 h
  refine RouteP.map (botMap hG) (fun e he => botMap_edge hs hG he) ?_ ?_ h'
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, (botMap_den hs hG ha).2 x hd⟩
  · rintro a ⟨⟨x, hx, hd⟩, ha⟩; exact ⟨x, hx, (botMap_den hs hG ha).2 x hd⟩

/-! ## The sandwich as one instance of extremal decision -/

/-- The completions of a presentation, as a family of interpretations. -/
def completions (P : Pres) : Set (Interp compSig ℕ) := {I | ∃ G, P.Completes G ∧ I = compInterp P G}

theorem bot_mem (hr : P.resolved = true) : compInterp P P.bot ∈ completions P :=
  ⟨_, P.bot_completes hr, rfl⟩

theorem top_mem (hr : P.resolved = true) : compInterp P P.top ∈ completions P := by
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, P.bot_completes hr⟩
  exact ⟨_, P.top_completes h1 h2, rfl⟩

/-- The bottom maps into every member of the family. -/
theorem bot_maps (hs : P.struct = true) :
    ∀ I ∈ completions P, Nonempty (Hom (compInterp P P.bot) I) := by
  rintro I ⟨G, hG, rfl⟩; exact ⟨botHom hs hG⟩

/-- Every member of the family maps into the top. -/
theorem top_maps : ∀ I ∈ completions P, Nonempty (Hom I (compInterp P P.top)) := by
  rintro I ⟨G, hG, rfl⟩; exact ⟨toTopHom hG⟩

/-- Satisfaction of the route sentence over the family is the route question over completions. -/
theorem forall_sat_iff (S T : List ℕ) (ℓ : ℕ) :
    (∀ I ∈ completions P, sat I Assign.empty (routeFml S T ℓ)) ↔
      ∀ G, P.Completes G → P.Ans G S T ℓ := by
  constructor
  · intro h G hG; exact (ans_iff_sat hG S T ℓ).2 (h _ ⟨G, hG, rfl⟩)
  · rintro h I ⟨G, hG, rfl⟩; exact (ans_iff_sat hG S T ℓ).1 (h G hG)

theorem exists_sat_iff (S T : List ℕ) (ℓ : ℕ) :
    (∃ I ∈ completions P, sat I Assign.empty (routeFml S T ℓ)) ↔
      ∃ G, P.Completes G ∧ P.Ans G S T ℓ := by
  constructor
  · rintro ⟨I, ⟨G, hG, rfl⟩, h⟩; exact ⟨G, hG, (ans_iff_sat hG S T ℓ).2 h⟩
  · rintro ⟨G, hG, h⟩; exact ⟨_, ⟨G, hG, rfl⟩, (ans_iff_sat hG S T ℓ).1 h⟩

/-- **Both halves of the sandwich by extremal decision**: for a presentation with sound containment
and resolved known connections, a route question holds in every completion iff it holds in the bottom,
and in some completion iff it holds in the top. -/
theorem sandwich (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    ((∀ G, P.Completes G → P.Ans G S T ℓ) ↔ P.Ans P.bot S T ℓ) ∧
      ((∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔ P.Ans P.top S T ℓ) := by
  obtain ⟨hall, hex⟩ := extremal_decision (bot_mem hr) (top_mem hr) (bot_maps hs) top_maps
    (routeFml_posEx S T ℓ)
  obtain ⟨_, hb, hbe⟩ := bot_mem (P := P) hr
  obtain ⟨_, ht, hte⟩ := top_mem (P := P) hr
  rw [forall_sat_iff] at hall
  rw [exists_sat_iff] at hex
  refine ⟨hall.trans (ans_iff_sat (P.bot_completes hr) S T ℓ).symm, hex.trans ?_⟩
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, P.bot_completes hr⟩
  exact (ans_iff_sat (P.top_completes h1 h2) S T ℓ).symm

/-- **Possible no by one evaluation at the bottom**, derived from extremal decision (the statement of
`Form.Pres.possNo_iff`). -/
theorem possNo_iff_of_hom (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) ↔
      ¬ sat (compInterp P P.bot) Assign.empty (routeFml S T ℓ) := by
  rw [← ans_iff_sat (P.bot_completes hr), ← (sandwich hs hr S T ℓ).1]
  constructor
  · rintro ⟨G, hG, hn⟩ h; exact hn (h G hG)
  · intro h; by_contra hc; push Not at hc; exact h hc

open Classical in
/-- **The verdict of a route question over all completions, from the bottom and the top.** -/
theorem route_verdict (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    (Question.mk .tt (routeFml S T ℓ)).verdict (completions P) =
      Cascade.Verdict.ofPoss ⟨decide (P.Ans P.top S T ℓ), decide (¬ P.Ans P.bot S T ℓ), false⟩ := by
  rw [extremal_verdict (bot_mem hr) (top_mem hr) (bot_maps hs) top_maps (routeFml_posEx S T ℓ)]
  obtain ⟨h1, h2⟩ := (P.nonempty_iff).1 ⟨_, P.bot_completes hr⟩
  rw [← ans_iff_sat (P.top_completes h1 h2) S T ℓ, ← ans_iff_sat (P.bot_completes hr) S T ℓ]

end

end Cascade.Language.Completions

/-! ## Sound containment is a well-formedness condition -/

namespace Form.Pres
variable (P : Pres)

/-- The `j`-th declared whole above `o`, following the first declared whole of each referent. -/
def ancestor : Nat → Nat → Option Nat
  | 0, o => some o
  | j + 1, o => match P.parentOf o with
    | some w => ancestor j w
    | none => none

theorem ancestor_one (o : Nat) : P.ancestor 1 o = P.parentOf o := by
  cases h : P.parentOf o <;> simp [ancestor, h]

theorem ancestor_add : ∀ (i j o : Nat), P.ancestor (i + j) o = (P.ancestor i o).bind (P.ancestor j)
  | 0, j, o => by simp [ancestor]
  | i + 1, j, o => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    cases h : P.parentOf o with
    | none => simp [ancestor, h]
    | some w => simp only [ancestor, h]; exact ancestor_add i j w

/-- **The ancestor walk lists exactly the declared wholes within its fuel.** -/
theorem mem_upsF_iff : ∀ (k o y : Nat), y ∈ P.upsF k o ↔ ∃ j ≤ k, P.ancestor j o = some y
  | 0, o, y => by
    simp only [upsF, List.mem_singleton, Nat.le_zero, exists_eq_left, ancestor, Option.some.injEq]
    exact eq_comm
  | k + 1, o, y => by
    cases h : P.parentOf o with
    | none =>
      simp only [upsF, h, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, Nat.zero_le _, rfl⟩
      · rintro ⟨j, -, hj⟩
        cases j with
        | zero => simp only [ancestor, Option.some.injEq] at hj; exact hj.symm
        | succ j => simp [ancestor, h] at hj
    | some w =>
      simp only [upsF, h, List.mem_cons, mem_upsF_iff k w y]
      constructor
      · rintro (rfl | ⟨j, hj, hw⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact ⟨j + 1, by omega, by simp only [ancestor, h]; exact hw⟩
      · rintro ⟨j, hj, hw⟩
        cases j with
        | zero => simp only [ancestor, Option.some.injEq] at hw; exact Or.inl hw.symm
        | succ j => simp only [ancestor, h] at hw; exact Or.inr ⟨j, by omega, hw⟩

variable {P}

/-- Under closure of the declared referents under declared wholes, every declared whole of a
declared referent is declared. -/
theorem ancestor_mem_refs (hcl : ∀ o ∈ P.refs, ∀ w, P.parentOf o = some w → w ∈ P.refs) :
    ∀ (j o y : Nat), o ∈ P.refs → P.ancestor j o = some y → y ∈ P.refs
  | 0, o, y, ho, h => by simp only [ancestor, Option.some.injEq] at h; exact h ▸ ho
  | j + 1, o, y, ho, h => by
    cases hp : P.parentOf o with
    | none => simp [ancestor, hp] at h
    | some w =>
      simp only [ancestor, hp] at h
      exact ancestor_mem_refs hcl j w y (hcl o ho w hp) h

/-- **Fuel `refs.length` reaches every declared whole** of a declared referent, when the declared
referents are closed under declared wholes: the walk revisits a referent within that many steps
(pigeonhole), and from then on it repeats. -/
theorem exists_ancestor_le (hcl : ∀ o ∈ P.refs, ∀ w, P.parentOf o = some w → w ∈ P.refs)
    {o : Nat} (ho : o ∈ P.refs) :
    ∀ (j y : Nat), P.ancestor j o = some y → ∃ j' ≤ P.refs.length, P.ancestor j' o = some y := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro y hy
    by_cases hj : j ≤ P.refs.length
    · exact ⟨j, hj, hy⟩
    have hsome : ∀ i ≤ j, ∃ v, P.ancestor i o = some v := by
      intro i hi
      cases hv : P.ancestor i o with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have := P.ancestor_add i (j - i) o
        rw [show i + (j - i) = j by omega, hv, hy] at this
        cases this
    -- two of the first `refs.length + 1` ancestors coincide
    obtain ⟨a, ha, b, hb, hab, he⟩ : ∃ a ∈ List.range (P.refs.length + 1),
        ∃ b ∈ List.range (P.refs.length + 1), a ≠ b ∧ P.ancestor a o = P.ancestor b o := by
      refine Classical.byContradiction fun hno => ?_
      have hnd : ((List.range (P.refs.length + 1)).map fun i => P.ancestor i o).Nodup :=
        List.Nodup.map_on (fun a ha b hb h => Classical.byContradiction fun hab =>
          hno ⟨a, ha, b, hb, hab, h⟩) List.nodup_range
      have hsub : ((List.range (P.refs.length + 1)).map fun i => P.ancestor i o) ⊆
          P.refs.map some := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
        obtain ⟨u, hu⟩ := hsome i (by rw [List.mem_range] at hi; omega)
        rw [hu]
        exact List.mem_map.2 ⟨u, ancestor_mem_refs hcl i o u ho hu, rfl⟩
      have := hnd.length_le_of_subset hsub
      simp only [List.length_map, List.length_range] at this
      omega
    rw [List.mem_range] at ha hb
    -- from the later of the two, the walk repeats the earlier one
    have shift : ∀ a b, a < b → b ≤ P.refs.length → P.ancestor a o = P.ancestor b o →
        ∃ j' < j, P.ancestor j' o = some y := by
      intro a b hlt hb he
      refine ⟨a + (j - b), by omega, ?_⟩
      rw [P.ancestor_add, he, ← P.ancestor_add, show b + (j - b) = j by omega, hy]
    obtain ⟨j', hj', hy'⟩ : ∃ j' < j, P.ancestor j' o = some y := by
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact shift a b h (by omega) he
      · exact shift b a h (by omega) he.symm
    exact ih j' hj' y hy'

/-- **Under closure under declared wholes, the computed containment is the full one**: `ups o` lists
every declared whole of `o`, however many steps up. -/
theorem mem_ups_iff_ancestor (hcl : ∀ o ∈ P.refs, ∀ w, P.parentOf o = some w → w ∈ P.refs)
    {o y : Nat} (ho : o ∈ P.refs) : y ∈ P.ups o ↔ ∃ j, P.ancestor j o = some y := by
  rw [ups, mem_upsF_iff]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => exists_ancestor_le hcl ho j y h⟩

/-- **Sound containment is exactly closure of the declared referents under declared wholes**:
`struct` holds iff the declared whole of every declared referent is itself declared.  It is a
well-formedness condition on the declarations, not a further hypothesis: when it holds the fuel of
`ups` reaches every declared whole (`mem_ups_iff_ancestor`) and containment is transitive. -/
theorem struct_iff : P.struct = true ↔ ∀ o ∈ P.refs, ∀ w, P.parentOf o = some w → w ∈ P.refs := by
  constructor
  · intro hs o ho w hw
    exact (P.struct_up hs ho (P.mem_ups_parent (List.length_pos_of_mem ho) hw)).1
  · intro hcl
    simp only [struct, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, List.any_eq_true]
    intro o ho x hx
    obtain ⟨i, hi, hix⟩ := (P.mem_upsF_iff _ o x).1 hx
    refine ⟨⟨ancestor_mem_refs hcl i o x ho hix, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨j, -, hjy⟩ := (P.mem_upsF_iff _ x y).1 hy
      have hij : P.ancestor (i + j) o = some y := by rw [P.ancestor_add, hix]; exact hjy
      exact (mem_ups_iff_ancestor hcl ho).2 ⟨_, hij⟩
    · cases i with
      | zero => simp only [ancestor, Option.some.injEq] at hix; exact Or.inl hix.symm
      | succ i =>
        right
        rw [P.ancestor_add] at hix
        cases hc : P.ancestor i o with
        | none => rw [hc] at hix; cases hix
        | some c =>
          rw [hc, Option.bind_some, P.ancestor_one] at hix
          exact ⟨c, (P.mem_upsF_iff _ o c).2 ⟨i, by omega, hc⟩, hix⟩

/-- **Sound containment holds whenever the wholes of declared parts are declared.** -/
theorem struct_of_parent (h : ∀ q ∈ P.parent, q.1 ∈ P.refs → q.2 ∈ P.refs) : P.struct = true := by
  refine struct_iff.2 fun o ho w hw => ?_
  unfold parentOf at hw
  cases hf : P.parent.find? (fun p => p.1 == o) with
  | none => simp [hf] at hw
  | some q =>
    simp only [hf, Option.map_some, Option.some.injEq] at hw
    have h1 : q.1 = o := by simpa using List.find?_some hf
    exact hw ▸ h q (List.mem_of_find?_eq_some hf) (h1 ▸ ho)

/-- **Every presentation that mentions only declared referents has sound containment**; in
particular the check `struct` in `wellDeclared` follows from `mentionsOK`. -/
theorem struct_of_mentionsOK (h : P.mentionsOK = true) : P.struct = true := by
  simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact struct_of_parent fun q hq _ => (h.1.1.1.1 q hq).2

end Form.Pres

namespace Cascade.Language.Completions
open Form Form.Pres

/-! ## Undeclared wholes: what the transfer uses sound containment for -/

namespace NonTransitive

/-- Point `1` under the open holder `2`; above `2` a chain through the undeclared `3`, `4` to the
declared `5`; known `2 — 2`.  Containment is computed with three steps of fuel, so `5` is a whole of
`2` but not of `1`, although `2` is a whole of `1`. -/
def P : Pres := ⟨[1, 2, 5], [(1, 2), (2, 3), (3, 4), (4, 5)], [2], [], [], [(2, 2)], [], []⟩

/-- The known connection realized by a loop on the point `1`; `2` has a further leaf `7`. -/
def G : Comp := ⟨[1, 7], fun a => if a = 1 then some 1 else if a = 7 then some 2 else none, [(1, 1)]⟩

theorem resolved : P.resolved = true := by decide
theorem not_struct : P.struct = false := by decide

/-- The chain leaves the declared referents: the declared whole `3` of `2` is not declared, so
containment is not sound (`Form.Pres.struct_iff`). -/
theorem undeclared_whole : P.parentOf 2 = some 3 ∧ 3 ∉ P.refs := by decide

/-- `5` is a declared whole of `1` four steps up, beyond the fuel `refs.length = 3` of `ups`. -/
theorem whole_beyond_fuel : P.ancestor 4 1 = some 5 ∧ 5 ∉ P.ups 1 := by decide

/-- Containment computed with that fuel is not transitive here. -/
theorem not_transitive : (2 ∈ P.ups 1) ∧ (5 ∈ P.ups 2) ∧ 5 ∉ P.ups 1 := by decide

theorem G_completes : P.Completes G := (P.completesB_iff G).1 (by decide)

theorem G_no : ¬ P.Ans G [5] [5] 1 := fun h => absurd ((P.ansB_iff G_completes _ _ _).2 h) (by decide)

theorem bot_yes : P.Ans P.bot [5] [5] 1 := (P.ans_bot_iff _ _ _).2 (by decide)

/-- **No homomorphism of the bottom into this completion.** -/
theorem no_bot_hom : ¬ Nonempty (Hom (compInterp P P.bot) (compInterp P G)) := by
  rintro ⟨f⟩
  apply G_no
  rw [ans_iff_sat G_completes]
  exact f.sentence_of_posEx (routeFml_posEx _ _ _)
    ((ans_iff_sat (P.bot_completes resolved) _ _ _).1 bot_yes)

/-- **The lower half fails without sound containment**: `no` is possible, the bottom answers yes. -/
theorem possNo_fails :
    P.resolved = true ∧ (∃ G, P.Completes G ∧ ¬ P.Ans G [5] [5] 1) ∧ P.Ans P.bot [5] [5] 1 :=
  ⟨resolved, ⟨G, G_completes, G_no⟩, bot_yes⟩

/-- The procedure declines this presentation as malformed. -/
theorem declined : P.ask [5] [5] 1 = .unsupported msgMalformed := by
  have he : P.endpointsOK [5] [5] = true := by decide
  have hw : P.wellDeclared = false := by decide
  simp [Pres.ask, he, hw]

end NonTransitive

end Cascade.Language.Completions
