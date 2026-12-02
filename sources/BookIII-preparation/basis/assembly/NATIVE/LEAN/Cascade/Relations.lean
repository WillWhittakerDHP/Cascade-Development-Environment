import Cascade.Semantics
import Cascade.Reference.Consequences
import Mathlib.Order.Setoid.Partition

/-!
# Cascade.Relations — how π, co-reference, qualification, reports and answer partitions relate

Four *different* relations, on four different carriers:

| relation                    | carrier                          | here                              |
|-----------------------------|----------------------------------|-----------------------------------|
| π(x) (orthogonal components)| immediate subblobs `σ(x)` of one blob | `FinHigraph.piRel`           |
| co-reference in `W`         | descriptions, one world          | `corefIn` (a partial equivalence) |
| qualification κ in `W`      | descriptions, one world (subset) | the restrictor of `allQ`/`someQ`  |
| answer equivalence of `q`   | admissible worlds                | `answerSetoid`                    |

Proved connections (no identity between them is claimed):

* co-reference is a partial equivalence on descriptions, reflexive exactly on the denoting ones
  (`corefIn_symm`, `corefIn_trans`, `corefIn_refl_iff`), and it does not depend on the
  organization (`coref_org_independent`);
* constituency is π-blind (`constituent_pi_blind`) while meaning membership is π-sensitive
  (`member_pi_sensitive`, a countermodel);
* the answer kernel of any question partitions the admissible worlds (`answer_partition`).  For a
  component-placement question the answer is a function of the description's referent alone
  (`inComponent_answer_via_ref`), so its answer partition is coarser than the kernel of reference
  (`inComponent_ker_le`); relabelling the components through a map `g` transports the question
  (`inComponent_coarsen`).  The general kernel algebra is `ker_comp`, `ker_comp_injective` and
  `ker_le_of_factor`;
* a qualification is a question parameter: admissibility never mentions the question
  (`possible_indep_question`), whereas adding the qualifying formula as a constraint is a
  different input that changes the answer (`filter_changes_answer`);
* reports constrain worlds only through their policy (`record_reports_inert`, proved here for the
  organization semantics); `strict` implies `ifDenotes` and is strictly stronger
  (`strict_imp_ifDenotes`, `ifDenotes_not_strict`); `strict` forces denotation
  (`strict_forces_denotation`) and turns conflicting testimony into distinct bearers
  (`strict_conflict_forbids_coref`).  These, and the co-reference lemmas above, restate results of the
  reference language for every atom supplier (`Cascade.Reference.Consequences`) and are derived from
  them; the two `strict_*` lemmas are their instances for admissible inputs carrying an organization.
-/

namespace Cascade
open FinHigraph

/-! ## Co-reference -/

def corefIn (W : World) (d e : Nat) : Prop := ∃ b, W.ref d = some b ∧ W.ref e = some b

theorem corefIn_symm {W : World} {d e : Nat} (h : corefIn W d e) : corefIn W e d :=
  Reference.corefA_symm h

theorem corefIn_trans {W : World} {d e f : Nat} (h1 : corefIn W d e) (h2 : corefIn W e f) :
    corefIn W d f :=
  Reference.corefA_trans h1 h2

theorem corefIn_refl_iff (W : World) (d : Nat) : corefIn W d d ↔ W.ref d ≠ none :=
  Reference.corefA_refl_iff W d

theorem fsem_coref_iff (I W L env t u) :
    fsem I W L env (.coref t u) ↔ corefIn W (t.eval env) (u.eval env) := by rw [fsem]; rfl

/-- Co-reference has the same meaning under *any* organization, laws or other input data. -/
theorem coref_org_independent (I I' : Input) (W : World) (L L' : List Law) (env : List Nat)
    (t u : Tm) : fsem I W L env (.coref t u) ↔ fsem I' W L' env (.coref t u) := by
  rw [fsem_coref_iff, fsem_coref_iff]

/-! ## π: constituency is blind, meaning membership is not -/

/-- Constituency does not depend on π (the component labelling). -/
theorem constituent_pi_blind (O : Org) (comp' : Fin O.n → Fin O.n → Nat) (x : Fin O.n) (b : Nat) :
    ConstituentOf { O.H with comp := comp' } O.μ x b ↔ ConstituentOf O.H O.μ x b :=
  FinHigraph.constituent_pi_blind O.H O.μ { O.H with comp := comp' } rfl x b

/-- A two-atom blob, partitioned (atoms in different components) or not. -/
def tinyH (part : Bool) : FinHigraph 3 where
  sub := fun x => if x.val = 0 then [1, 2] else []
  comp := fun _ y => if part && y.val = 2 then 1 else 0
  edge := []

def tinyμ : Fin 3 → List Nat := fun x => if x.val = 1 then [0] else if x.val = 2 then [1] else []

/-- **Countermodel: meaning membership is π-sensitive.**  The same σ and μ; only π differs. -/
theorem member_pi_sensitive :
    ¬ OrdMeans (tinyH true) tinyμ 0 (.atom 0) ∧ OrdMeans (tinyH false) tinyμ 0 (.atom 0) ∧
    (ConstituentOf (tinyH true) tinyμ 0 0 ↔ ConstituentOf (tinyH false) tinyμ 0 0) := by
  refine ⟨not_means_atom_of_partitioned _ _ (by decide) 0, ?_, ?_⟩
  · refine OrdMeans.union (y := 1) (by decide) (by decide) (by decide) ?_
    exact OrdMeans.atom (by decide) (by decide)
  · exact FinHigraph.constituent_pi_blind _ _ _ rfl 0 0

/-! ## Answer partitions live on worlds -/

/-- Answer equivalence of a question, on admissible worlds. -/
noncomputable def answerSetoid (I : Input) (q : Question) : Setoid {W // Admissible I W} :=
  Setoid.ker (fun W => answerOf I q W.1)

theorem answer_partition (I : Input) (q : Question) :
    Setoid.IsPartition (answerSetoid I q).classes :=
  Setoid.isPartition_classes _

/-- For "is `d`'s bearer in component `c` of `X`?" (presupposing that `d` refers), the answer is
a function of `d`'s referent alone, so the answer partition on worlds is induced, along
reference, by a classification of candidate bearers (by `fsem`, that classification is the
σ/μ/π-defined component participation).  This theorem states only the factorisation through
reference; π enters through the meaning of `inComponent`. -/
theorem inComponent_answer_via_ref (I : Input) (X c d : Nat) (W W' : World)
    (h : W.ref d = W'.ref d) :
    answerOf I ⟨.denotes (.d d), .inComponent X c (.d d)⟩ W =
      answerOf I ⟨.denotes (.d d), .inComponent X c (.d d)⟩ W' := by
  unfold answerOf
  have e1 : fsem I W I.laws [] (.denotes (.d d)) ↔ fsem I W' I.laws [] (.denotes (.d d)) := by
    rw [fsem, fsem]; simp [Tm.eval, h]
  have e2 : fsem I W I.laws [] (.inComponent X c (.d d)) ↔
      fsem I W' I.laws [] (.inComponent X c (.d d)) := by
    rw [fsem, fsem]; simp [Tm.eval, h]
  by_cases a : fsem I W I.laws [] (.denotes (.d d)) <;>
    by_cases b : fsem I W I.laws [] (.inComponent X c (.d d)) <;> simp_all

/-! ## Qualification is a parameter, not a world filter -/

/-- Definitional: the possible answers of a question are computed over `Admissible I`, which
does not take the question as an argument. -/
theorem possible_indep_question (I : Input) (q : Question) (a : Ans) :
    PossibleAns I q a ↔ ∃ W, Admissible I W ∧ answerOf I q W = a := Iff.rfl

/-- The empty organization (no blobs). -/
def emptyOrg : Org := ⟨0, ⟨fun x => x.elim0, fun x => x.elim0, []⟩, fun x => x.elim0⟩

/-- One description that may or may not refer to bearer 0. -/
def I0 : Input := ⟨1, [[none, some 0]], emptyOrg, [], [], [], []⟩
/-- The same input with the qualification "`d0` refers" imposed as a world filter. -/
def I0f : Input := { I0 with constraints := [.denotes (.d 0)] }
def qDen : Question := ⟨.tt, .denotes (.d 0)⟩

theorem I0_candOf (d : Nat) : I0.candOf d = if d = 0 then [none, some 0] else [none] := by
  unfold Input.candOf I0
  by_cases h : d = 0
  · subst h; rfl
  · have : ¬ d < 1 := by omega
    simp [h, this]

def wNone : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
def wSome : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩

theorem adm_I0_none : Admissible I0 wNone :=
  ⟨fun d => by rw [I0_candOf]; split <;> simp [wNone],
   fun d b _ h => by simp [wNone] at h, fun c hc => by simp [I0] at hc,
   fun r hr => by simp [I0] at hr⟩

theorem adm_I0_some : Admissible I0 wSome :=
  ⟨fun d => by rw [I0_candOf]; split <;> simp_all [wSome],
   fun d b _ _ => rfl, fun c hc => by simp [I0] at hc, fun r hr => by simp [I0] at hr⟩

theorem answer_qDen (I : Input) (W : World) :
    answerOf I qDen W = if W.ref 0 = none then .no else .yes := by
  unfold answerOf qDen
  rw [fsem, fsem]
  simp only [Tm.eval, ite_true]
  by_cases h : W.ref 0 = none <;> simp [h]

theorem semantic_I0 : semanticAnswer I0 qDen = .underdetermined ⟨true, true, false⟩ := by
  have hy : PossibleAns I0 qDen .yes := ⟨wSome, adm_I0_some, by rw [answer_qDen]; simp [wSome]⟩
  have hn : PossibleAns I0 qDen .no := ⟨wNone, adm_I0_none, by rw [answer_qDen]; simp [wNone]⟩
  have hi : ¬ PossibleAns I0 qDen .inapplicable := by
    rintro ⟨W, -, h⟩; rw [answer_qDen] at h; split at h <;> cases h
  simp only [semanticAnswer, possSem, hy, hn, hi, decide_true, decide_false, Verdict.ofPoss]

theorem semantic_I0f : semanticAnswer I0f qDen = .determined .yes := by
  rw [semanticAnswer_determined_iff]
  refine ⟨⟨wSome, ⟨adm_I0_some.dom, adm_I0_some.exist, ?_, adm_I0_some.rep⟩⟩, ?_⟩
  · intro c hc
    simp only [I0f, I0, List.mem_singleton] at hc; subst hc
    rw [fsem]; simp [wSome, Tm.eval]
  · intro W hW
    have := hW.cons (.denotes (.d 0)) (by simp [I0f])
    rw [fsem] at this
    rw [answer_qDen]; simp only [Tm.eval] at this; simp [this]

/-- **Countermodel: implementing a qualification as a world filter changes an answer.** -/
theorem filter_changes_answer : semanticAnswer I0 qDen ≠ semanticAnswer I0f qDen := by
  rw [semantic_I0, semantic_I0f]; simp

/-! ## Reports constrain only through policy -/

/-- With the `record` policy everywhere, reports are inert. -/
theorem record_reports_inert (I : Input) (hrec : ∀ r ∈ I.reports, I.policyOf r.source = .record)
    (W : World) : Admissible I W ↔ Admissible { I with reports := [] } W := by
  constructor
  · intro h
    refine ⟨h.dom, h.exist, fun c hc => ?_, fun r hr => by simp at hr⟩
    exact (fsem_congr I { I with reports := [] } rfl rfl W _ _ c).mpr (h.cons c hc)
  · intro h
    refine ⟨h.dom, h.exist, fun c hc => ?_, fun r hr => ?_⟩
    · exact (fsem_congr I { I with reports := [] } rfl rfl W _ _ c).mp (h.cons c hc)
    · rw [hrec r hr]; trivial

/-- Strict policy forces the reported description to refer. -/
theorem strict_forces_denotation {I : Input} {W : World} (hW : Admissible I W) {r : Report}
    (hr : r ∈ I.reports) (hs : I.policyOf r.source = .strict) : W.ref r.desc ≠ none :=
  Reference.reportHolds_strict_denotes (hs ▸ hW.rep r hr)

/-- Strict policy turns conflicting testimony into distinct bearers. -/
theorem strict_conflict_forbids_coref {I : Input} {W : World} (hW : Admissible I W)
    {r s : Report} (hr : r ∈ I.reports) (hs : s ∈ I.reports)
    (pr : I.policyOf r.source = .strict) (ps : I.policyOf s.source = .strict)
    (ha : r.attr = s.attr) (hc : r.claim ≠ s.claim) : ¬ corefIn W r.desc s.desc :=
  Reference.reportHolds_strict_conflict (pr ▸ hW.rep r hr) (ps ▸ hW.rep s hs) ha hc

/-! ## Report policies -/

theorem strict_imp_ifDenotes (W : World) (r : Report) (h : reportHolds W r .strict) :
    reportHolds W r .ifDenotes :=
  Reference.reportHolds_strict_imp_ifDenotes W r h

/-- `ifDenotes` is strictly weaker: it holds of a non-denoting description, `strict` does not. -/
theorem ifDenotes_not_strict :
    ∃ (W : World) (r : Report), reportHolds W r .ifDenotes ∧ ¬ reportHolds W r .strict :=
  Reference.reportHolds_ifDenotes_not_strict

/-! ## Kernel algebra -/

/-- The kernel of a composite is the pullback of the outer kernel. -/
theorem ker_comp {W B A : Type} (g : W → B) (f : B → A) :
    Setoid.ker (f ∘ g) = Setoid.comap g (Setoid.ker f) := by
  ext a b; rfl

/-- Composing with an injective map loses nothing. -/
theorem ker_comp_injective {W B A : Type} (g : W → B) {f : B → A} (hf : Function.Injective f) :
    Setoid.ker (f ∘ g) = Setoid.ker g := by
  ext a b
  change f (g a) = f (g b) ↔ g a = g b
  exact ⟨fun h => hf h, fun h => congrArg f h⟩

/-- Factoring a question through another coarsens its partition. -/
theorem ker_le_of_factor {W B A : Type} (q : W → B) (f : B → A) :
    Setoid.ker q ≤ Setoid.ker (f ∘ q) := by
  intro a b h
  change q a = q b at h
  change f (q a) = f (q b)
  rw [h]

/-! ## Component placement: pullback along reference, transport along relabelling -/

/-- **Pullback.**  The answer partition of a component-placement question is coarser than the
kernel of the description's reference. -/
theorem inComponent_ker_le (I : Input) (X c d : Nat) :
    Setoid.ker (fun W : {W // Admissible I W} => W.1.ref d) ≤
      answerSetoid I ⟨.denotes (.d d), .inComponent X c (.d d)⟩ := by
  intro W W' h
  exact (inComponent_answer_via_ref I X c d W.1 W'.1 h)

/-- **Transport along relabelling.**  Relabel the components of every blob through `g` (same σ,
same μ).  If `X` stays partitioned, "in component `c`" under the coarse labels is "in some
component `c₀` with `g c₀ = c`" under the fine ones. -/
theorem inComponent_coarsen (I : Input) (H' : FinHigraph I.org.n) (g : Nat → Nat)
    (hsub : H'.sub = I.org.H.sub) (hcomp : ∀ x y, H'.comp x y = g (I.org.H.comp x y))
    {X : Nat} (hX : X < I.org.n) (hp : I.org.H.partitioned ⟨X, hX⟩ = true)
    (hp' : H'.partitioned ⟨X, hX⟩ = true) (W : World) (L : List Law) (env : List Nat) (c : Nat)
    (t : Tm) :
    fsem { I with org := { I.org with H := H' } } W L env (.inComponent X c t) ↔
      ∃ c0, g c0 = c ∧ fsem I W L env (.inComponent X c0 t) := by
  rw [fsem]
  simp only [fsem]
  constructor
  · rintro ⟨b, hb, h, -, y, hy, hc⟩
    simp only [FinHigraph.component, List.mem_filter, hsub, hcomp, beq_iff_eq] at hy
    exact ⟨I.org.H.comp ⟨X, h⟩ y, hy.2, b, hb, h, hp, y,
      by simp [FinHigraph.component, hy.1],
      (FinHigraph.constituent_pi_blind I.org.H I.org.μ H' hsub y b).mp hc⟩
  · rintro ⟨c0, hg, b, hb, h, -, y, hy, hc⟩
    refine ⟨b, hb, h, hp', y, ?_,
      (FinHigraph.constituent_pi_blind I.org.H I.org.μ H' hsub y b).mpr hc⟩
    simp only [FinHigraph.component, List.mem_filter, beq_iff_eq] at hy ⊢
    refine ⟨hsub ▸ hy.1, ?_⟩
    rw [hcomp, hy.2, hg]

end Cascade
