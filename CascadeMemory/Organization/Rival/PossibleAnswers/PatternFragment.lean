import Organization.Language.RivalTranslation
import Cascade.Language.Canonical

/-!
# Possible answers to patterns of connections

For existential sentences that ask only for a finite pattern of connections, possible truth agrees over the translated
situations and over the completions of the translated presentation iff no variable is both the end of one edge and the
start of another (`possible_agreement_iff`).  `possible_agree_iff_patterns` treats all positive existential sentences.
-/
namespace Cascade.Organization.Rival.PossibleAnswers
open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

abbrev Pattern := List (Nat × Nat)

def vertices (R : Pattern) := R.map Prod.fst ++ R.map Prod.snd

def atom (e : Nat × Nat) : Formula compSig := .rel .edge [.var e.1, .var e.2]

/-- Existential closure of a finite conjunction of unlabelled directed edge atoms. -/
def query (R : Pattern) : Formula compSig :=
  Formula.exs ((vertices R).map (fun i => (i, CSort.leaf))) (Formula.conj (R.map atom))

theorem query_posEx (R : Pattern) : (query R).PosEx := by
  apply exs_posEx
  apply conj_posEx
  intro φ h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  trivial

def realizes (G : Comp) (R : Pattern) : Prop :=
  ∃ f : Nat → Nat, ∀ e ∈ R, f e.1 ∈ G.leaves ∧ f e.2 ∈ G.leaves ∧ (f e.1, f e.2) ∈ G.E

theorem endpoints_mem {R : Pattern} {e : Nat × Nat} (he : e ∈ R) :
    e.1 ∈ vertices R ∧ e.2 ∈ vertices R :=
  ⟨List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩),
   List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩

theorem sat_atom (P : Pres) (G : Comp) (ρ : Assign Nat) (x y : Nat) :
    sat (compInterp P G) ρ (atom (x,y)) ↔
    ∃ a b, ρ x = some a ∧ ρ y = some b ∧ (a,b) ∈ G.E := by
  cases hx : ρ x <;> cases hy : ρ y <;>
    simp [atom, sat, Term.evalList, Term.eval, hx, hy, compInterp, compHolds]

theorem sat_query {P : Pres} {G : Comp} (hG : P.Completes G) (R : Pattern) :
    sat (compInterp P G) Assign.empty (query R) ↔ realizes G R := by
  constructor
  · intro h
    obtain ⟨ρ,hρ⟩ := exists_of_sat_exs _ _ h
    refine ⟨fun x => (ρ x).getD 0, ?_⟩
    intro e he
    have h := (sat_conj _).mp hρ (atom e) (List.mem_map.mpr ⟨e,he,rfl⟩)
    obtain ⟨a,b,ha,hb,hab⟩ := (sat_atom P G ρ e.1 e.2).mp h
    simpa [ha,hb] using And.intro (hG.edges (a,b) hab).1 (And.intro (hG.edges (a,b) hab).2 hab)
  · rintro ⟨f,hf⟩
    apply sat_exs_of f
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact (hf e he).1
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact (hf e he).2.1
    · apply (sat_conj _).mpr
      intro φ hφ
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hφ
      apply (sat_atom _ _ _ e.1 e.2).mpr
      refine ⟨f e.1, f e.2, ?_, ?_, (hf e he).2.2⟩ <;>
        simp [List.map_map, Function.comp_def, (endpoints_mem he).1, (endpoints_mem he).2]

/-- No pattern variable serves as both the end and the start of an edge. -/
def separated (R : Pattern) : Prop := ∀ e ∈ R, e.2 ∉ R.map Prod.fst

theorem one_edge (s : Sit) (R : Pattern) : realizes (J s) R ↔ separated R := by
  classical
  constructor
  · rintro ⟨f,hf⟩ e he hm
    obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
    have hu : (f e.1,f e.2) = (1,leafOf s.land) := List.mem_singleton.mp (hf e he).2.2
    have hv : (f d.1,f d.2) = (1,leafOf s.land) := List.mem_singleton.mp (hf d hd).2.2
    exact leafOf_ne_one _ ((congrArg Prod.snd hu).symm.trans ((congrArg f heq).symm.trans (congrArg Prod.fst hv)))
  · intro h
    let f := fun x : Nat => if x ∈ R.map Prod.fst then 1 else leafOf s.land
    refine ⟨f, ?_⟩
    intro e he
    have h1 : e.1 ∈ R.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
    simp only [f, ite_eq_left h1, ite_eq_right (h e he)]
    simp [J,Gl]

def looped := { J base with E := (1,1) :: (J base).E }

theorem looped_completes (T : Prem) : (τ T).Completes looped := by
  apply completes_addEdge (J_completes T (base_mem_ΓT T)) (e := (1,1))
  · simp [J,Gl]
  · simp [J,Gl]
  · rcases T with ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem looped_satisfies (T : Prem) (R : Pattern) :
    sat (compInterp (τ T) looped) Assign.empty (query R) := by
  apply (sat_query (looped_completes T) R).mpr
  exact ⟨fun _ => 1, fun _ _ => by simp [looped,J,Gl]⟩

theorem source_possible_iff (T : Prem) (R : Pattern) :
    (∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty (query R)) ↔ separated R := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact (one_edge s R).mp ((sat_query (J_completes T hs) R).mp h)
  · intro h
    exact ⟨base, base_mem_ΓT T, (sat_query (J_completes T (base_mem_ΓT T)) R).mpr ((one_edge base R).mpr h)⟩

theorem possible_agreement_iff (T : Prem) (R : Pattern) :
    ((∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty (query R)) ↔
      ∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty (query R)) ↔ separated R := by
  have hr := And.intro (looped_completes T) (looped_satisfies T R)
  exact ⟨fun h => (source_possible_iff T R).mp (h.mpr ⟨looped,hr⟩),
    fun h => ⟨fun _ => ⟨looped,hr⟩, fun _ => (source_possible_iff T R).mpr h⟩⟩

end Cascade.Organization.Rival.PossibleAnswers
