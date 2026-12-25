import CascadeMemory.Choice.Transversal.JointObservationModels
import CascadeMemory.Choice.Transversal.Allowance

/-!
# Inserted, adaptive and undetermined disturbance

Reading an extra test in the middle of an order keeps the order sufficient, for every downward-closed issue, when its
effect changes no later reading of the order (`seqSufficient_insert`).  The meet condition for ordered observations can
hold although every effect changes readings (`meetAt_ordered_of_disturbing`).

Performing a question tree is following the same tree with each question replaced by its history test
(`settles_onHistories_iff`), and with a response available some tree of a given shape answers correctly on `Γ`
exactly when every nonempty part without a common response is split on its route (`exists_answer_iff_splitOnRoute`).
When a test may leave the subject in any of several states, the hitting form holds, for every downward-closed issue,
over states paired with the choices that disturbance makes (`possibleRecords_mem_iff_hits`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Redescription

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal ExactConverses Settling Allowance
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (after)

variable {S ι O Y : Type} (r : ι → S → O) (e : ι → S → S)

theorem seqSufficient_insert {I : Issue S} (hI : IsLowerSet I) {α β : List ι} {i : ι} {Γ : Set S}
    (h : ∀ p ∈ prefSet β, ∀ s, hist r e p (e i s) = hist r e p s) (hs : SeqSufficient r e I (α ++ β) Γ) :
    SeqSufficient r e I (α ++ i :: β) Γ := by
  refine (forall_seqSufficient_imp_iff r e _ _ Γ).2 (fun x _ y _ => ?_) I hI hs
  clear hs
  rename_i hx hy; clear hx hy
  induction α generalizing x y with
  | nil =>
    simp only [List.nil_append, readSeq_cons, List.cons.injEq, readSeq_eq_iff]
    exact fun hxy p hp => by simpa only [h p hp] using hxy.2 p hp
  | cons j α ih =>
    simp only [List.cons_append, readSeq_cons, List.cons.injEq]
    exact And.imp_right (ih _ _)

theorem meetAt_ordered_of_disturbing :
    let r (_ : Bool) (s : Bool) := s
    let e (_ : Bool) (s : Bool) := !s
    ¬ NonDisturbing r e ∧ ∀ ord : Set Bool → List Bool, (∀ J i, i ∈ ord J ↔ i ∈ J) →
      ∀ J Γ, MeetAt (ordered r e ord) J Γ := by
  intro r e
  have h (σ : List Bool) (x y : Bool) : readSeq r e σ x = readSeq r e σ y ↔ ∀ i ∈ σ, x = y := by
    cases σ with
    | nil => simp [readSeq_nil]
    | cons i σ => exact ⟨fun h _ _ => (List.cons.inj h).1, fun h => by rw [h i (by simp)]⟩
  refine ⟨fun h => by simpa [r, e] using h true true true, fun ord hord J Γ x _ y _ => ?_⟩
  simp [ordered, h, hord]

/-- The response reached when the question tree is performed on `s`, each test changing the state after it is read. -/
def answer : Tree ι O Y → S → Y
  | .done y, _ => y
  | .ask i k, s => answer (k (r i s)) (e i s)

/-- The question tree with each question replaced by its history: the tests `τ` performed before it, and it. -/
def onHistories (τ : List ι) : Tree ι O Y → Tree (List ι × ι) O Y
  | .done y => .done y
  | .ask i k => .ask (τ, i) fun o => onHistories (τ ++ [i]) (k o)

variable {r e} in
theorem settles_onHistories_iff (R : S → Y → Prop) (σ : Tree ι O Y) (τ : List ι) (Γ : Set S) :
    settles R (hist r e) (onHistories τ σ) Γ ↔ ∀ s ∈ Γ, R s (answer r e σ (after e τ s)) := by
  induction σ generalizing τ Γ with
  | done y => rfl
  | ask i k ih =>
    simp only [onHistories, settles, ih, answer, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨fun h s hs => h _ s ⟨hs, rfl⟩, by rintro h _ s ⟨hs, rfl⟩; exact h s hs⟩

theorem exists_answer_iff_splitOnRoute [Nonempty Y] (R : S → Y → Prop) (τ : Tree ι O Unit) (Γ : Set S) :
    (∃ σ : Tree ι O Y, shape σ = τ ∧ ∀ s ∈ Γ, R s (answer r e σ s)) ↔
      ∀ T ⊆ Γ, T.Nonempty → T ∉ mentionSome R → splitOnRoute (hist r e) (onHistories [] τ) T := by
  have hsh (σ : Tree ι O Y) (l : List ι) : shape (onHistories l σ) = onHistories l (shape σ) := by
    induction σ generalizing l with
    | done y => rfl
    | ask i k ih => simp [onHistories, shape, ih]
  have hex (τ : Tree ι O Unit) (l : List ι) (σ' : Tree (List ι × ι) O Y) (h : shape σ' = onHistories l τ) :
      ∃ σ, shape σ = τ ∧ onHistories l σ = σ' := by
    induction τ generalizing l σ' with
    | done u => cases σ' with
      | done y => exact ⟨.done y, rfl, rfl⟩
      | ask => cases h
    | ask i k ih => cases σ' with
      | done => cases h
      | ask j k' =>
        simp only [shape, onHistories, Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.ask.injEq] at h
        choose σ h1 h2 using fun o => ih o _ (k' o) (congrFun h.2 o)
        exact ⟨.ask i σ, by simp [shape, h1], by simp [onHistories, h2, h.1]⟩
  rw [← fillable_iff_splitOnRoute]
  constructor
  · rintro ⟨σ, rfl, h⟩
    exact ⟨_, hsh σ [], (settles_onHistories_iff R σ [] Γ).2 h⟩
  · rintro ⟨σ', h, hs⟩
    obtain ⟨σ, h1, rfl⟩ := hex τ [] σ' h
    exact ⟨σ, h1, (settles_onHistories_iff R σ [] Γ).1 hs⟩

/-- The records that reading a sequence in order can give, when test `i` may leave state `s` in any state of `E i s`. -/
def possibleRecords (E : ι → S → Set S) : List ι → S → Set (List O)
  | [], _ => {[]}
  | i :: σ, s => {l | ∃ s' ∈ E i s, ∃ l' ∈ possibleRecords E σ s', l = r i s :: l'}

/-- One step of a test on a state paired with the choices to be made at this step and the later ones: the first choice
gives the next state. -/
def chosenEffect (i : ι) (p : S × (ℕ → ι → S → S)) : S × (ℕ → ι → S → S) := (p.2 0 i p.1, fun n => p.2 (n + 1))

theorem possibleRecords_mem_iff_hits {E : ι → S → Set S} (hE : ∀ i s, (E i s).Nonempty) {I : Issue S}
    (hI : IsLowerSet I) (σ : List ι) (Γ : Set S) :
    (∀ s ∈ Γ, ∀ l ∈ possibleRecords r E σ s, {s' ∈ Γ | l ∈ possibleRecords r E σ s'} ∈ I) ↔
      ∀ T ⊆ {p : S × (ℕ → ι → S → S) | p.1 ∈ Γ ∧ ∀ n i s, p.2 n i s ∈ E i s}, T.Nonempty → Prod.fst '' T ∉ I →
        ∃ h, h.1 ++ [h.2] <+: σ ∧ Breaks (hist (fun i p => r i p.1) chosenEffect) h T := by
  have hrec (σ : List ι) (s : S) (l : List O) : l ∈ possibleRecords r E σ s ↔
      ∃ ω : ℕ → ι → S → S, (∀ n i s, ω n i s ∈ E i s) ∧ readSeq (fun i p => r i p.1) chosenEffect σ (s, ω) = l := by
    choose c hc using hE
    induction σ generalizing s l with
    | nil => exact ⟨fun h => ⟨fun _ => c, fun _ => hc, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
    | cons i σ ih =>
      simp only [possibleRecords, Set.mem_setOf_eq, ih, readSeq_cons, chosenEffect]
      constructor
      · classical
        rintro ⟨s', hs', _, ⟨ω, hω, rfl⟩, rfl⟩
        refine ⟨fun n => n.casesOn (fun j t => if j = i ∧ t = s then s' else c j t) ω, ?_, by simp⟩
        rintro (_ | n) j t
        · change (if j = i ∧ t = s then s' else c j t) ∈ E j t
          split_ifs with h
          · rwa [h.1, h.2]
          · exact hc j t
        · exact hω n j t
      · rintro ⟨ω, hω, rfl⟩
        exact ⟨_, hω 0 i s, _, ⟨_, fun n => hω (n + 1), rfl⟩, rfl⟩
  refine Iff.trans ?_ (seqSufficient_iff_hits _ _ (I := {T | Prod.fst '' T ∈ I})
    (fun _ _ h hs => hI (Set.image_mono h) hs) σ _)
  have hcell (s : S) (ω : ℕ → ι → S → S) : Prod.fst '' seqCell (fun i p => r i p.1) chosenEffect σ
      {p | p.1 ∈ Γ ∧ ∀ n i s, p.2 n i s ∈ E i s} (s, ω) =
      {s' ∈ Γ | readSeq (fun i p => r i p.1) chosenEffect σ (s, ω) ∈ possibleRecords r E σ s'} := by
    ext s'
    simp [seqCell, hrec, and_assoc]
  constructor
  · rintro h ⟨s, ω⟩ ⟨hs, hω⟩
    change Prod.fst '' _ ∈ I
    exact hcell s ω ▸ (h s hs _ ((hrec σ s _).2 ⟨ω, hω, rfl⟩))
  · intro h s hs l hl
    obtain ⟨ω, hω, rfl⟩ := (hrec σ s l).1 hl
    exact hcell s ω ▸ h (s, ω) ⟨hs, hω⟩

end Cascade.Choice.Transversal.Redescription
