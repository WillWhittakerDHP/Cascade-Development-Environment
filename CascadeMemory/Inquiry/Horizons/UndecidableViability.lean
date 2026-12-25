import CascadeMemory.ChoiceSystem.Predecessor.Computable
import CascadeMemory.Inquiry.Horizons.FiniteSurvival

/-!
# Decidable horizons, undecidable viability

Let `Q e i` say that program `e` has halted within `i` steps.  Add countdowns to two systems: one that runs on as long
as `e` has not halted, and one whose start picks once a stage `i`, which can hold exactly if `e` has halted by then.
By `FiniteSurvival.stages` and `FiniteSurvival.atLimit` their horizons and the limit of these do not depend on `e`.
Yet the start of the first is viable exactly when `e` never halts (`start_mem_V_running`), and that of the second
exactly when `e` halts (`start_mem_V_holding`).

That a program never halts is not recursively enumerable, and halting within a given number of steps is computable
(`halting_computable_not_rePred`, for programs coded by `ℕ` and run on input `0`).  For every `Q` such that
`¬ ∃ i, Q e i` is not recursively enumerable in `e`, over any indexed class containing both systems for every
`e`, with their indices computable from `e`, a recursively enumerable set of true verdicts on viability omits a true
positive and a true negative one (`exists_uncertified_start`).
The two systems are computably presented before the countdowns are added (`computablyPresented`).  Both answers to
the question whether a state is the start are present at every horizon, and the positive one is given by a viable state
iff the start is viable (`image_eq_start`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.UndecidableViability

open ChoiceSystem.Predecessor FiniteSurvival

/-- Stage `i` leads to stage `i + 1` as long as `Q i` fails.  The start is `0`. -/
def running (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = c ∧ ¬ Q c, fun _ c => {c + 1}⟩

/-- The start `0` leads to each stage `i`, coded `i + 1`, and stage `i` leads to itself if `Q i` holds. -/
def holding (Q : ℕ → Prop) : ChoiceSys ℕ ℕ := ⟨Set.univ, fun s c => s = 0 ∨ s = c + 1 ∧ Q c, fun _ c => {c + 1}⟩

theorem start_mem_V_running (Q : ℕ → Prop) : .inl 0 ∈ V (extend (running Q)) ↔ ∀ i, ¬ Q i := by
  rw [kernel, Sum.inl_injective.mem_set_image]
  constructor
  · intro h i
    have hV : ∀ i, i ∈ V (running Q) := fun i => by
      induction i with
      | zero => exact h
      | succ i ih => obtain ⟨-, _, ⟨rfl, -⟩, hr⟩ := (P _).map_gfp.ge ih; exact hr rfl
    obtain ⟨-, _, ⟨rfl, h⟩, -⟩ := (P _).map_gfp.ge (hV i)
    exact h
  · exact fun h => (P (running Q)).le_gfp (a := Set.univ)
      (fun i _ => ⟨trivial, i, ⟨rfl, h i⟩, Set.subset_univ _⟩) trivial

theorem start_mem_V_holding (Q : ℕ → Prop) : .inl 0 ∈ V (extend (holding Q)) ↔ ∃ i, Q i := by
  rw [kernel, Sum.inl_injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨-, i, -, hr⟩ := (P _).map_gfp.ge h
    obtain ⟨-, j, hj | hj, -⟩ := (P _).map_gfp.ge (hr rfl)
    exacts [(Nat.succ_ne_zero i hj).elim, ⟨j, hj.2⟩]
  · rintro ⟨i, hi⟩
    refine (P _).le_gfp (a := {0, i + 1}) ?_ (.inl rfl)
    rintro _ (rfl | rfl)
    exacts [⟨trivial, i, .inl rfl, by simp [holding]⟩, ⟨trivial, i, .inr ⟨rfl, hi⟩, by simp [holding]⟩]

theorem computablyPresented {Q : ℕ → ℕ → Prop} (hQ : ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) :
    ComputablyPresented (fun e => running (Q e)) ∧ ComputablyPresented fun e => holding (Q e) := by
  classical
  have hq : Computable fun x : (ℕ × ℕ) × ℕ => decide (Q x.1.1 x.2) :=
    hQ.decide.comp ((Computable.fst.comp .fst).pair .snd)
  have hs : Computable fun x : (ℕ × ℕ) × ℕ => x.1.2 := Computable.snd.comp .fst
  have heq := (Primrec.eq (α := ℕ)).decide.to_comp
  have hadm : ComputablePred fun x : ℕ × ℕ => x.2 ∈ (Set.univ : Set ℕ) :=
    Computable.computablePred (by simpa using Computable.const true)
  have hr : ComputablePred fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.2 ∈ ({x.1.2 + 1} : Set ℕ) :=
    Computable.computablePred (heq.comp .snd (Computable.succ.comp (Computable.snd.comp .fst)))
  refine ⟨⟨hadm, ?_, hr⟩, hadm, ?_, hr⟩ <;> refine Computable.computablePred ?_
  · exact (Primrec.and.to_comp.comp (heq.comp hs .snd) (Primrec.not.to_comp.comp hq)).of_eq fun _ => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [running]
  · exact (Primrec.or.to_comp.comp (heq.comp hs (.const 0)) (Primrec.and.to_comp.comp
      (heq.comp hs (Computable.succ.comp .snd)) hq)).of_eq fun _ => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [holding]

theorem halting_computable_not_rePred :
    let Q : ℕ → ℕ → Prop := fun e i => (Nat.Partrec.Code.evaln i (Denumerable.ofNat Nat.Partrec.Code e) 0).isSome
    (ComputablePred fun x : ℕ × ℕ => Q x.1 x.2) ∧ ¬ REPred fun e => ¬ ∃ i, Q e i := by
  refine ⟨Computable.computablePred ?_, fun h => ComputablePred.halting_problem_not_re 0 ?_⟩
  · simpa using (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat _).comp .fst)).pair (.const 0)))).to_comp
  · have hc : REPred fun c : Nat.Partrec.Code => ¬ ∃ i,
        (Nat.Partrec.Code.evaln i (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) 0).isSome :=
      Partrec.comp h Computable.encode
    refine hc.of_eq fun c => not_congr ?_
    simp only [Denumerable.ofNat_encode, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete,
      Option.isSome_iff_exists]
    exact exists_comm

theorem exists_uncertified {α β : Type} [Primcodable α] [Primcodable β] {p : α → Prop}
    (hp : ¬ REPred fun e => ¬ p e) {W : β → Prop} {a b : α → β} (ha : Computable a) (hb : Computable b)
    (hA : ∀ e, W (a e) ↔ ¬ p e) (hB : ∀ e, W (b e) ↔ p e) {Cert : β × Bool → Prop} (hc : REPred Cert)
    (hs : ∀ x v, Cert (x, v) → (v = true ↔ W x)) :
    (∃ e, W (a e) ∧ ¬ Cert (a e, true)) ∧ ∃ e, ¬ W (b e) ∧ ¬ Cert (b e, false) := by
  have hc' {f : α → β × Bool} (hf : Computable f) : REPred fun e => Cert (f e) :=
    Partrec.comp (f := fun x => Part.assert (Cert x) fun _ => Part.some ()) hc hf
  constructor <;> by_contra! h <;> refine hp ?_
  · refine (hc' (ha.pair (.const true))).of_eq fun e => ?_
    exact ⟨fun h' => (hA e).1 ((hs _ _ h').1 rfl), fun h' => h e ((hA e).2 h')⟩
  · refine (hc' (hb.pair (.const false))).of_eq fun e => ?_
    exact ⟨fun h' hpe => by simpa using (hs _ _ h').2 ((hB e).2 hpe), fun h' => h e fun hW => h' ((hB e).1 hW)⟩

theorem exists_uncertified_start {α ι : Type} [Primcodable α] [Primcodable ι] {Q : α → ℕ → Prop}
    (hQ : ¬ REPred fun e => ¬ ∃ i, Q e i) {N : ι → ChoiceSys (ℕ ⊕ ℕ) (ℕ ⊕ ℕ)} {a b : α → ι} (ha : Computable a)
    (hb : Computable b) (hA : ∀ e, N (a e) = extend (running (Q e))) (hB : ∀ e, N (b e) = extend (holding (Q e)))
    {Cert : (ι × (ℕ ⊕ ℕ)) × Bool → Prop} (hc : REPred Cert)
    (hs : ∀ x v, Cert (x, v) → (v = true ↔ x.2 ∈ V (N x.1))) :
    (∃ e, .inl 0 ∈ V (N (a e)) ∧ ¬ Cert ((a e, .inl 0), true)) ∧
      ∃ e, .inl 0 ∉ V (N (b e)) ∧ ¬ Cert ((b e, .inl 0), false) :=
  exists_uncertified (W := fun x : ι × (ℕ ⊕ ℕ) => x.2 ∈ V (N x.1)) hQ (ha.pair (.const (.inl 0)))
    (hb.pair (.const (.inl 0))) (fun e => by simp [hA, start_mem_V_running])
    (fun e => by simp [hB, start_mem_V_holding]) hc hs

theorem image_eq_start (M : ChoiceSys ℕ ℕ) (h0 : 0 ∈ M.adm) :
    (∀ n, (· = Sum.inl 0) '' iter (extend M) n = {True, False}) ∧
      (True ∈ (· = Sum.inl 0) '' V (extend M) ↔ .inl 0 ∈ V (extend M)) := by
  refine ⟨fun n => Set.Subset.antisymm (fun p _ => (em p).imp (by simp_all) (by simp_all)) ?_, by simp⟩
  rw [stages]
  rintro _ (rfl | rfl)
  exacts [⟨.inl 0, h0, by simp⟩, ⟨.inr n, le_refl n, by simp⟩]

end Cascade.Inquiry.Horizons.UndecidableViability
