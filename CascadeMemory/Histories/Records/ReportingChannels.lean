import CascadeMemory.Histories.Records.Alignments

/-!
# What a report restricts, and through what

An absent report excludes histories only through the condition of the channel it would have come by.  With the channel's
condition a coordinate of the cases, silence leaves that condition open and settles that nothing occurred in `S` exactly
when `S` is covered under every condition admitted (`silentThrough_iff`).

Let `G i` hold the pairs of a condition of its channel and a history that report `i` allows.  If each report comes by a
channel of its own and the conditions of different channels are unrelated, the reports together are a family of
restrictions on histories alone (`own_channels`).  This fails if reports share a channel: in `shared_channel` nothing
came at the first of two dates and a report came at the second; each fact alone allows an occurrence at both dates, and
together they exclude one at the first.

The report that `P` holds of everything in a nonempty `A` is the union of the reports about its members exactly when
they allow the same histories (`ofEach_eq_iUnion_iff`).  If the premises are consistent, `Premises.states_at` gives the
states possible at one date under a law, a definition, reports and silence.  If every case has a truthful reply other
than `r`, the sets of cases that `r` can leave under a truthful rule for replying are the subsets of the admitted cases
in which the content `K r` holds (`exists_truthful_rule_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Cascade.Family (restrict)
open Edits.Examples.MissingA2 (silentExact silence_settles_iff)

variable {T C H M R : Type}

/-! ## The condition of the channel -/

/-- The conditions `c ∈ C₀` of a channel together with the histories in which it has nothing to report: in condition
`c` it reports exactly the occurrences in `Cov c`.  A failed channel is one with `Cov c = ∅`. -/
def silentThrough (C₀ : Set C) (Cov : C → Set T) : Set (C × Set T) := {p | p.1 ∈ C₀ ∧ p.2 ∈ silentExact (Cov p.1)}

theorem silentThrough_iff (C₀ : Set C) (Cov : C → Set T) (S : Set T) :
    Prod.fst '' silentThrough C₀ Cov = C₀ ∧
      ((∀ p ∈ silentThrough C₀ Cov, ∀ t ∈ S, t ∉ p.2) ↔ ∀ c ∈ C₀, S ⊆ Cov c) := by
  refine ⟨Set.ext fun c => ⟨?_, fun hc => ⟨(c, ∅), ⟨hc, Set.empty_inter _⟩, rfl⟩⟩, ?_⟩
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · simp only [← silence_settles_iff]
    exact ⟨fun h c hc x hx => h (c, x) ⟨hc, hx⟩, fun h p hp => h p.1 hp.1 p.2 hp.2⟩

theorem own_channels {ι : Type} (G : ι → Set (C × H)) :
    {h | ∃ c : ι → C, ∀ i, (c i, h) ∈ G i} = ⋂ i, Prod.snd '' G i := by
  ext h; simp [Classical.skolem]

theorem shared_channel :
    let silent := silentThrough Set.univ fun works : Bool => if works then {false} else (∅ : Set Bool)
    let received : Set (Bool × Set Bool) := {p | p.1 = true ∧ true ∈ p.2}
    Set.univ ∈ Prod.snd '' silent ∩ Prod.snd '' received ∧ ∀ p ∈ silent ∩ received, false ∉ p.2 := by
  refine ⟨⟨⟨(false, Set.univ), ⟨trivial, by simp [silentExact]⟩, rfl⟩,
    ⟨(true, Set.univ), ⟨rfl, trivial⟩, rfl⟩⟩, ?_⟩
  rintro ⟨c, h⟩ ⟨⟨-, hs⟩, rfl, -⟩ hf
  exact Set.eq_empty_iff_forall_notMem.1 hs false ⟨hf, rfl⟩

/-! ## A report about a set of cases -/

/-- The histories allowed by the report that `P` holds of everything in `A`. -/
def ofEach (P : M → H → Prop) (A : Set M) : Set H := {h | ∀ a ∈ A, P a h}

theorem ofEach_eq_iUnion_iff (P : M → H → Prop) (A : Set M) :
    ofEach P A = ⋃ a ∈ A, ofEach P {a} ↔ (A.Nonempty ∨ IsEmpty H) ∧ ∀ h, ∀ a ∈ A, ∀ b ∈ A, P a h → P b h := by
  simp only [ofEach, Set.ext_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, exists_prop]
  refine ⟨fun H => ⟨?_, fun h a ha b hb hp => (H h).2 ⟨a, ha, hp⟩ b hb⟩, fun ⟨h₀, H⟩ h => ⟨fun hA => ?_, ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun hA => ⟨fun h => ?_⟩
    obtain ⟨a, ha, -⟩ := (H h).1 fun a ha => (hA ⟨a, ha⟩).elim
    exact hA ⟨a, ha⟩
  · obtain ⟨a, ha⟩ | h₀ := h₀
    · exact ⟨a, ha, hA a ha⟩
    · exact (h₀.false h).elim
  · rintro ⟨a, ha, hp⟩ b hb
    exact H h a ha b hb hp

theorem ofEach_unsupplied (P : M → H → Prop) :
    ofEach P ∅ = Set.univ ∧ ⋃ A ∈ {A : Set M | A.Nonempty}, ofEach P A = {h | ∃ a, P a h} := by
  refine ⟨by simp [ofEach], Set.ext fun h => ?_⟩
  simp only [ofEach, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨_, ⟨a, ha⟩, h⟩ => ⟨a, h a ha⟩, fun ⟨a, h⟩ => ⟨{a}, ⟨a, rfl⟩, by simpa using h⟩⟩

/-! ## The sources of restriction -/

/-- What is supplied about a course of states: a law asserted at every date; the definition of the term in which reports
are made; the values reported at each date, everything where there is no report; and a kind of state that would have
been reported at the dates in `Cov`, and was not.  A law relating the states at different dates is not of this form. -/
structure Premises (T V B : Type) where
  law : Set V
  defn : V → B
  reported : T → Set B
  kind : Set V
  Cov : Set T

namespace Premises

variable {V B : Type}

def courses (P : Premises T V B) : Set (T → V) :=
  {h | ∀ t, h t ∈ P.law ∧ P.defn (h t) ∈ P.reported t ∧ (t ∈ P.Cov → h t ∉ P.kind)}

theorem states_at (P : Premises T V B) (hP : P.courses.Nonempty) (t : T) :
    (· t) '' P.courses = {v ∈ P.law | P.defn v ∈ P.reported t ∧ (t ∈ P.Cov → v ∉ P.kind)} := by
  classical
  obtain ⟨h, hh⟩ := hP
  refine Set.Subset.antisymm (by rintro _ ⟨g, hg, rfl⟩; exact hg t)
    fun v hv => ⟨Function.update h t v, fun s => ?_, by simp⟩
  rcases eq_or_ne s t with rfl | hs
  · obtain ⟨h₁, h₂, h₃⟩ := hv
    simpa using ⟨h₁, h₂, h₃⟩
  · simpa [hs] using hh s

end Premises

theorem exists_truthful_rule_iff {K : R → M → Prop} {Γ Δ : Set M} {r : R}
    (hr : ∀ m, ∃ r', r' ≠ r ∧ K r' m) :
    (∃ rule : M → R, (∀ m, K (rule m) m) ∧ restrict Γ (fun m => rule m = r) = Δ) ↔ Δ ⊆ restrict Γ (K r) := by
  classical
  constructor
  · rintro ⟨rule, h, rfl⟩
    exact Edits.Examples.MissingA4.selected_sub_compatible K rule h Γ r
  · intro h
    choose other ho hK using hr
    refine ⟨fun m => if m ∈ Δ then r else other m, fun m => ?_,
      Set.ext fun m => ⟨fun hm => ?_, fun hm => ⟨(h hm).1, if_pos hm⟩⟩⟩
    · dsimp only; split_ifs with hm
      · exact (h hm).2
      · exact hK m
    · by_contra hn
      exact ho m (by simpa [hn] using hm.2)

end Cascade.Histories.Records
