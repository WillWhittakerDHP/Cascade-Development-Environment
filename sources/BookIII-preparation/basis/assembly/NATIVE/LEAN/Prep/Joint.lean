import Prep.Ops

/-!
# Prep.Joint — a question as a family of alternatives **with its joint patterns**

`Inquiry.Issue` records, per alternative, whether it is possible.  It loses which alternatives
hold *together* (`Inquiry.Examples.which_marginals_lose_joint`).  Here the answer to a family of
`k` alternatives is the set of **realized patterns**: Boolean vectors `v` such that some
admissible interpretation makes alternative `i` true exactly when `v i` is.

* `Realized I alts v` — the declarative definition;
* `patternFml alts v` — the formula of one pattern;
* `jointFamily I alts b` — the executable: one polar run per pattern, **`2^k` runs**
  (`length_patterns`).  The exponential output is the price of the joint family and is not
  hidden: `k` alternatives can have `2^k` realized patterns.
* `jointFamily_correct` — each run's `yes`-bit is exactly `Realized`.

The alternatives may be one request under different supplied relations ("same bathroom,
different questions"); this is how joint patterns connect to preparation: they are not a
different account of what a question is, but the shape of the *answer* when several prepared
questions must be read jointly (`jointPrepared`).  A polar question is the case `k = 1` (plus
applicability), cf. `Inquiry.polarIssue_partition`.
-/

namespace Prep
open Cascade Inquiry

/-- All Boolean vectors of length `k`. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (patterns k).flatMap (fun v => [true :: v, false :: v])

theorem length_flatMap_two (l : List (List Bool)) :
    (l.flatMap (fun v => [true :: v, false :: v])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

theorem length_patterns : ∀ k, (patterns k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [patterns, length_flatMap_two, length_patterns k, Nat.pow_succ, Nat.mul_comm]

/-- The literal of alternative `φ` under polarity `b`. -/
def lit (p : Fml × Bool) : Fml := if p.2 then p.1 else .not p.1

/-- The formula "exactly this pattern". -/
def patternFml (alts : List Fml) (v : List Bool) : Fml :=
  ((alts.zip v).map lit).foldr .and .tt

/-- **Realized pattern** (declarative). -/
def Realized (I : Input) (alts : List Fml) (v : List Bool) : Prop :=
  ∃ W, Admissible I W ∧ ∀ p ∈ alts.zip v, (fsem I W I.laws [] p.1 ↔ p.2 = true)

theorem fsem_lit (I : Input) (W : World) (L : List Law) (env : List Nat) (p : Fml × Bool) :
    fsem I W L env (lit p) ↔ (fsem I W L env p.1 ↔ p.2 = true) := by
  rcases p with ⟨φ, b⟩
  cases b <;> simp [lit, fsem_not]

theorem fsem_patternFml (I : Input) (W : World) (L : List Law) (env : List Nat)
    (alts : List Fml) (v : List Bool) :
    fsem I W L env (patternFml alts v) ↔
      ∀ p ∈ alts.zip v, (fsem I W L env p.1 ↔ p.2 = true) := by
  unfold patternFml
  rw [fsem_foldr_and]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, fsem_lit]

theorem fmlOK_foldr_and (I : Input) (nL dep : Nat) :
    ∀ l : List Fml, (∀ φ ∈ l, I.fmlOK nL dep φ = true) →
      I.fmlOK nL dep (l.foldr .and .tt) = true
  | [], _ => by simp [Input.fmlOK]
  | φ :: l, h => by
    simp only [List.foldr_cons, Input.fmlOK, Bool.and_eq_true]
    exact ⟨h φ List.mem_cons_self,
      fmlOK_foldr_and I nL dep l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

theorem fmlOK_patternFml (I : Input) (alts : List Fml) (v : List Bool)
    (hok : ∀ φ ∈ alts, I.fmlOK I.laws.length 0 φ = true) :
    I.fmlOK I.laws.length 0 (patternFml alts v) = true := by
  unfold patternFml
  apply fmlOK_foldr_and
  intro ψ hψ
  simp only [List.mem_map] at hψ
  obtain ⟨⟨φ, b⟩, hp, rfl⟩ := hψ
  have h1 : I.fmlOK I.laws.length 0 φ = true := hok φ (List.of_mem_zip hp).1
  cases b <;> simp [lit, Input.fmlOK, h1]

/-- The polar question testing one pattern. -/
def patternQ (alts : List Fml) (v : List Bool) : Question := probeQ (patternFml alts v)

/-- **The joint family, executably**: one polar run per Boolean pattern. -/
def jointFamily (I : Input) (alts : List Fml) (b : Option Nat) : List (List Bool × Outcome) :=
  (patterns alts.length).map (fun v => (v, Reference.run I (.polar (patternQ alts v)) b))

/-- Number of evaluator calls of `jointFamily`: exactly `2 ^ k`. -/
theorem length_jointFamily (I : Input) (alts : List Fml) (b : Option Nat) :
    (jointFamily I alts b).length = 2 ^ alts.length := by
  simp [jointFamily, length_patterns]

/-- **Correctness of the joint family.**  On a validated input with in-scope alternatives, the
unbudgeted run for pattern `v` returns a verdict whose `yes`-bit is exactly `Realized I alts v`. -/
theorem jointFamily_correct (I : Input) (alts : List Fml) (hwf : I.checkWF = true)
    (hok : ∀ φ ∈ alts, I.fmlOK I.laws.length 0 φ = true) (v : List Bool) :
    ∃ V, Reference.run I (.polar (patternQ alts v)) none = .verdict V ∧
      (V.poss.has .yes = true ↔ Realized I alts v) := by
  have hq : I.checkQ (patternQ alts v) = true := by
    simp [Input.checkQ, patternQ, probeQ, Input.fmlOK, fmlOK_patternFml I alts v hok]
  refine ⟨semanticAnswer I (patternQ alts v), Reference.run_eq_semanticAnswer I _ hwf hq, ?_⟩
  rw [semanticAnswer_poss_has, patternQ, probe_yes_iff]
  unfold Realized
  exact exists_congr fun W => and_congr_right fun _ => fsem_patternFml I W I.laws [] alts v

/-- `patterns k` is exactly the Boolean vectors of length `k` (so `jointFamily` enumerates
every pattern once per vector and never a truncated one). -/
theorem mem_patterns : ∀ (k : Nat) (v : List Bool), v ∈ patterns k ↔ v.length = k
  | 0, v => by simp [patterns, List.length_eq_zero_iff]
  | k + 1, v => by
    simp only [patterns, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩ <;> simp [(mem_patterns k w).mp hw]
    · intro h
      cases v with
      | nil => simp at h
      | cons b w =>
        have hw : w.length = k := by simpa using h
        exact ⟨w, (mem_patterns k w).mpr hw, by cases b <;> simp⟩

/-- Needs of a list of alternatives, each prepared as the body of a presupposition-free
request (so every check of `Prep.prepare` applies to every alternative, including the
evaluator's scope check on the constructed formula). -/
def jointNeeds (S : Catalogue) (I : Input) (rs : List RFml) : List PNeed :=
  (if I.checkWF = true then [] else [PNeed.inputMalformed]) ++
    rs.flatMap (fun r => match prepare S I ⟨.base .tt, r⟩ with
      | .ready _ => []
      | .blocked ns => ns)

/-- The joint family of several **prepared requests** over one input.  If any alternative is
blocked, the result is the list of needs: the joint family of a partly uninterpreted set of
alternatives is not defined.  The needs include every check of `Prep.prepare` (supplies,
validation, and the scope of each constructed alternative); every run is returned with its
outcome, verdict or not. -/
def jointPrepared (S : Catalogue) (I : Input) (rs : List RFml) (b : Option Nat) :
    Except (List PNeed) (List (List Bool × Outcome)) :=
  match jointNeeds S I rs with
  | [] => .ok (jointFamily I (rs.map (elabR (cOf S I))) b)
  | n :: ns => .error (n :: ns)

theorem jointNeeds_nil {S : Catalogue} {I : Input} {rs : List RFml}
    (h : jointNeeds S I rs = []) :
    I.checkWF = true ∧ ∀ r ∈ rs, ∃ q, prepare S I ⟨.base .tt, r⟩ = .ready q := by
  unfold jointNeeds at h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
  have hwf : I.checkWF = true := by
    by_cases hw : I.checkWF = true
    · exact hw
    · simp [hw] at h1
  refine ⟨hwf, fun r hr => ?_⟩
  cases hp : prepare S I ⟨.base .tt, r⟩ with
  | ready q => exact ⟨q, rfl⟩
  | blocked ns =>
    have hne := prepare_blocked_ne_nil hp
    have : ns = [] := by
      have h' := List.flatMap_eq_nil_iff.mp h2 r hr
      simpa [hp] using h'
    exact absurd this hne

/-- **Correctness of the joint family of prepared requests, in terms of the requests.**  If
every alternative prepares, then for every completion `σ` of the catalogue the unbudgeted run
for pattern `v` returns a verdict whose `yes`-bit says exactly: some admissible interpretation
makes request `i` true (under `σ`) precisely when `v i` is. -/
theorem jointPrepared_correct (S : Catalogue) (I : Input) (rs : List RFml)
    (h : jointNeeds S I rs = []) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (v : List Bool) :
    ∃ V, Reference.run I (.polar (patternQ (rs.map (elabR (cOf S I))) v)) none = .verdict V ∧
      (V.poss.has .yes = true ↔
        ∃ W, Admissible I W ∧ ∀ p ∈ rs.zip v, (rsem σ I W I.laws [] p.1 ↔ p.2 = true)) := by
  obtain ⟨hwf, hall⟩ := jointNeeds_nil h
  have hok : ∀ φ ∈ rs.map (elabR (cOf S I)), I.fmlOK I.laws.length 0 φ = true := by
    intro φ hφ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨q, hq⟩ := hall r hr
    obtain ⟨_, _, _, _, hc, _⟩ := (prepare_ready_iff S I _ q).mp hq
    simp only [Input.checkQ, elabQ, elabR, Bool.and_eq_true] at hc
    exact hc.2
  obtain ⟨V, hV, hyes⟩ := jointFamily_correct I (rs.map (elabR (cOf S I))) hwf hok v
  refine ⟨V, hV, hyes.trans ?_⟩
  unfold Realized
  refine exists_congr fun W => and_congr_right fun _ => ?_
  rw [List.zip_map_left]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Prod.map_fst,
    Prod.map_snd, id_eq]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  have hr : p.1 ∈ rs := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  obtain ⟨q, hq⟩ := hall p.1 hr
  obtain ⟨_, _, hb, _, _, _⟩ := (prepare_ready_iff S I _ q).mp hq
  rw [elab_fidelity S I W I.laws σ hσ p.1 hb []]

/-- **The same, about the list `jointPrepared` actually returns**: every entry is a Boolean
vector of the right length paired with a verdict whose `yes`-bit is exactly realizability of
that pattern by the requests. -/
theorem jointPrepared_ok_correct (S : Catalogue) (I : Input) (rs : List RFml)
    (fam : List (List Bool × Outcome)) (h : jointPrepared S I rs none = .ok fam)
    (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    ∀ p ∈ fam, p.1.length = rs.length ∧ ∃ V, p.2 = .verdict V ∧
      (V.poss.has .yes = true ↔
        ∃ W, Admissible I W ∧ ∀ q ∈ rs.zip p.1, (rsem σ I W I.laws [] q.1 ↔ q.2 = true)) := by
  unfold jointPrepared at h
  split at h
  · rename_i hn
    injection h with h
    subst h
    intro p hp
    simp only [jointFamily, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    refine ⟨by simpa using (mem_patterns _ v).mp hv, ?_⟩
    obtain ⟨V, hV, hy⟩ := jointPrepared_correct S I rs hn σ hσ v
    exact ⟨V, hV, hy⟩
  · cases h

end Prep
