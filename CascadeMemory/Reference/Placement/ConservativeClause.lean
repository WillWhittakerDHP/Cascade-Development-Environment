import CascadeMemory.Organization.CellScope.ReachedDescriptions
import CascadeMemory.Reference.Identity.ProfileLanguage
import CascadeMemory.Reference.Placement.ErasedPlacement
import CascadeMemory.Reference.Supplier.ConstrainedIntervals
import CascadeMemory.Reference.Supplier.NoAtoms

/-!
# When an existence clause changes no possible answer

A clause `R` requires that every bearer which `P` picks out under the supplier exists.  `Rule b` is the clause for one
placed bearer (`rule_iff`), `PlacedExists` the clause for every member (`placedExists_iff`).

* For one input and question, `R` changes no possible answer if every admissible situation has a supplier in the family
  that agrees with its own at the bearers referred to, and under which `P` picks out no bearer that is absent there and
  that a formula tests with `exists_` (`possibleAnsWhere_iff_of_match`).  The formulas are the constraints, the bodies
  of the laws and the two parts of the question (`tested`); a test in a law alone can matter (`law_test_changes`).  In
  particular `R` changes nothing if `P` picks out no tested bearer under any supplier of the family, since each supplier
  then matches itself.
* `R` changes no possible answer of any question on any input exactly when, for every supplier of the family, every
  finite set `E` of bearers and every finite set of entries at bearers outside `E`, some supplier of the family agrees
  with it at those entries while `P` picks out nothing in `E` (`conservative_iff`; for `Rule b`,
  `rule_conservative_iff`).  So closure under unplacing every bearer suffices for `PlacedExists`
  (`placedExists_conservative_of_unplace`), as closure under erasing does (`possibleAnsWhere_iff_of_effA_closed`).
  Closure under unplacing `b` is not necessary for `Rule b`, even for a finite family
  (`unplace_closure_not_necessary`), and for one input it suffices to have it at the suppliers with an admissible
  interpretation (`ExistenceRule.rule_conservative`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.Organization.CellScope.Listing (AgreeReached reached admissibleA_congr_reach)
open Cascade.Reference.Supplier (noAtoms)
open ExistenceRule EffectivePlacement

/-- The bearers a formula tests with `exists_`; calls to laws are not followed. -/
def testedIn : Fml → List ℕ
  | .exists_ b => [b]
  | .not p => testedIn p
  | .and p q | .or p q | .allQ p q | .someQ p q => testedIn p ++ testedIn q
  | _ => []

/-- The bearers tested with `exists_` in a constraint, in the body of a law or in the question. -/
def tested (I : InputA) (q : Question) : List ℕ :=
  (I.constraints ++ I.laws.map Law.body ++ [q.presup, q.body]).flatMap testedIn

theorem atomwise_testedIn {l : List ℕ} {φ : Fml} (h : ∀ b ∈ testedIn φ, b ∈ l) :
    Atomwise (fun | .exists_ b => b ∈ l | _ => True) φ := by
  induction φ <;> simp_all [Atomwise, testedIn, or_imp, forall_and]

theorem admissibleA_setEx {A : Atoms} {I : InputA} {q : Question} {W : World} {ex : ℕ → Bool}
    (href : ∀ d b, W.ref d = some b → ex b = true) (hex : ∀ b ∈ tested I q, ex b = W.ex b) (hW : AdmissibleA A I W) :
    AdmissibleA A I { W with ex } ∧ answerOfA A I q { W with ex } = answerOfA A I q W := by
  have hf (φ : Fml) (hφ : φ ∈ I.constraints ++ I.laws.map Law.body ++ [q.presup, q.body]) :
      Atomwise (fun | .exists_ b => b ∈ tested I q | _ => True) φ :=
    atomwise_testedIn fun b hb => List.mem_flatMap.2 ⟨φ, hφ, hb⟩
  have e (φ : Fml) (hφ : φ ∈ I.constraints ++ I.laws.map Law.body ++ [q.presup, q.body]) :
      fsemA A I.nDesc { W with ex } I.laws [] φ ↔ fsemA A I.nDesc W I.laws [] φ :=
    Identity.BearerAccounts.fsemA_congr (P := fun | .exists_ b => b ∈ tested I q | _ => True) (W := W)
      (W' := { W with ex }) (fun _ => rfl) hex
      (fun _ _ _ _ => .rfl) (fun _ _ _ _ _ => .rfl) _ _ φ
      (fun _ _ _ lw hl => hf _ (by simp [List.mem_map_of_mem hl])) (hf φ hφ)
  refine ⟨⟨hW.dom, fun d b _ => href d b, fun c hc => (e c (by simp [hc])).2 (hW.cons c hc), hW.rep⟩, ?_⟩
  unfold answerOfA
  rw [propext (e q.presup (by simp)), propext (e q.body (by simp))]

variable {R : Atoms → World → Prop} {P : Atoms → ℕ → Prop} {𝒜 : Set Atoms}

theorem rule_iff (b : ℕ) (A : Atoms) (W : World) : Rule b A W ↔ ∀ c, (c = b ∧ Placed A c) → W.ex c = true := by
  simp [Rule]

theorem placedExists_iff (A : Atoms) (W : World) :
    PlacedExists A W ↔ ∀ b, (∃ X, A.member X b) → W.ex b = true := by
  simp only [PlacedExists, forall_exists_index]; exact forall_comm

theorem possibleAnsWhere_iff_of_match (hR : ∀ A W, R A W ↔ ∀ b, P A b → W.ex b = true) {I : InputA} {q : Question}
    (h : ∀ A ∈ 𝒜, ∀ W, AdmissibleA A I W → ∃ A' ∈ 𝒜, (∀ b ∈ tested I q, W.ex b = false → ¬ P A' b) ∧
      AgreeReached A A' W (reached I q)) (a : Ans) :
    PossibleAnsWhere R 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  classical
  refine ⟨possibleAnsWhere_sub, ?_⟩
  rintro ⟨A, hA, W, hW, he⟩
  obtain ⟨A', hA', hn, hat⟩ := h A hA W hW
  obtain ⟨h₁, e₁⟩ := admissibleA_congr_reach hat hW
  obtain ⟨h₂, e₂⟩ := admissibleA_setEx (q := q) (ex := fun b => W.ex b || decide (b ∉ tested I q))
    (fun d b hb => by simp [ref_ex hW.dom hW.exist hb]) (fun b hb => by simp [hb]) h₁
  refine ⟨A', hA', _, h₂, (hR _ _).2 fun b hb => ?_, e₂.trans (e₁.symm.trans he)⟩
  by_cases ht : b ∈ tested I q
  · simpa using .inl (by simpa using mt (hn b ht) (not_not.2 hb))
  · simp [ht]

/-- Description `c` denotes bearer `c` if `S` has an entry at `c`, and nothing otherwise; the constraints say that no
bearer of `E` exists and which entries of `S` hold under `A`. -/
noncomputable def probe (A : Atoms) (E : Finset ℕ) (S : Finset (Key × ℕ)) : InputA :=
  open Classical in
  ⟨S.sup Prod.snd + 1, (List.range (S.sup Prod.snd + 1)).map fun c => if c ∈ S.image Prod.snd then [some c] else [none],
    [], [], E.toList.map (fun b => .not (.exists_ b)) ++
      S.toList.map (fun p => if A.holds p.1 p.2 then p.1.fml (.d p.2) else .not (p.1.fml (.d p.2))), []⟩

theorem conservative_iff (hR : ∀ A W, R A W ↔ ∀ b, P A b → W.ex b = true) :
    (∀ I q a, PossibleAnsWhere R 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a) ↔
      ∀ A ∈ 𝒜, ∀ (E : Finset ℕ) (S : Finset (Key × ℕ)), (∀ p ∈ S, p.2 ∉ E) →
        ∃ A' ∈ 𝒜, (∀ b ∈ E, ¬ P A' b) ∧ ∀ p ∈ S, (A.holds p.1 p.2 ↔ A'.holds p.1 p.2) := by
  classical
  constructor
  · intro h A hA E S hS
    have cand (c : ℕ) : (probe A E S).candOf c = if c ∈ S.image Prod.snd then [some c] else [none] := by
      by_cases hc : c < S.sup Prod.snd + 1
      · simp [InputA.candOf, probe, hc]
      · have : c ∉ S.image Prod.snd := fun hm => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
          exact hc (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))
        simp [InputA.candOf, probe, hc, this]
    have hW₀ : AdmissibleA A (probe A E S)
        ⟨fun c => if c ∈ S.image Prod.snd then some c else none, fun b => decide (b ∉ E), fun _ _ => false⟩ := by
      refine ⟨fun d => by rw [cand]; split <;> simp_all, fun d b _ hb => ?_, fun c hc => ?_, by simp [probe]⟩
      · obtain ⟨hm, rfl⟩ : d ∈ S.image Prod.snd ∧ d = b := by simpa using hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
        simpa using hS p hp
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
          simpa [fsemA] using hb
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
          have : ∃ k, (k, p.2) ∈ S := ⟨p.1, Finset.mem_toList.1 hp⟩
          split <;> simp_all [fsemA, fsemA_key, Tm.eval]
    obtain ⟨A', hA', W, hW, hr, -⟩ := (h (probe A E S) ⟨.tt, .tt⟩ .yes).2 ⟨A, hA, _, hW₀, by simp [answerOfA, fsemA]⟩
    refine ⟨A', hA', fun b hb hP => ?_, fun p hp => ?_⟩
    · have := hW.cons (.not (.exists_ b)) (by simp [probe, hb])
      rw [fsemA, fsemA] at this
      exact this ((hR _ _).1 hr b hP)
    · have href := hW.dom p.2
      rw [cand, if_pos (Finset.mem_image_of_mem _ hp), List.mem_singleton] at href
      have := hW.cons _ (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.2 hp)))
      split at this <;> rename_i hh <;>
        simp only [fsemA, fsemA_key, Tm.eval, href, Option.some.injEq, exists_eq_left'] at this
      · exact iff_of_true hh this
      · exact iff_of_false hh this
  · intro h I q a
    refine possibleAnsWhere_iff_of_match hR (fun A hA W hW => ?_) a
    let S := ((reached I q).filterMap fun p => (W.ref p.2).map (p.1, ·)).toFinset
    obtain ⟨A', hA', hn, hat⟩ := h A hA ((tested I q).toFinset.filter (W.ex · = false)) S fun p hp => by
      obtain ⟨_, _, _, _, hb, rfl⟩ : ∃ k d, (k, d) ∈ reached I q ∧ ∃ b, W.ref d = some b ∧ (k, b) = p := by
        simpa [S] using hp
      simp [ref_ex hW.dom hW.exist hb]
    exact ⟨A', hA', fun b hb he => hn b (by simp [hb, he]), fun p hp b hb =>
      hat (p.1, b) (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨p, hp, by simp [hb]⟩))⟩

theorem rule_conservative_iff {b : ℕ} :
    (∀ I q a, PossibleAnsWhere (Rule b) 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a) ↔
      ∀ A ∈ 𝒜, Placed A b → ∀ S : Finset (Key × ℕ), (∀ p ∈ S, p.2 ≠ b) →
        ∃ A' ∈ 𝒜, ¬ Placed A' b ∧ ∀ p ∈ S, (A.holds p.1 p.2 ↔ A'.holds p.1 p.2) := by
  rw [conservative_iff (rule_iff b)]
  refine ⟨fun h A hA _ S hS => ?_, fun h A hA E S hS => ?_⟩
  · simpa using h A hA {b} S (by simpa using hS)
  · by_cases hb : b ∈ E ∧ Placed A b
    · obtain ⟨A', hA', hn, hat⟩ := h A hA hb.2 S fun p hp e => hS p hp (e ▸ hb.1)
      exact ⟨A', hA', by rintro c - ⟨rfl, hp⟩; exact hn hp, hat⟩
    · exact ⟨A, hA, by rintro c hc ⟨rfl, hp⟩; exact hb ⟨hc, hp⟩, fun _ _ => .rfl⟩

theorem placedExists_conservative_of_unplace (hc : ∀ A ∈ 𝒜, ∀ b, unplace A b ∈ 𝒜) (I : InputA) (q : Question)
    (a : Ans) :
    PossibleAnsWhere PlacedExists 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  refine (conservative_iff placedExists_iff).2 (fun A hA E S hS => ?_) I q a
  suffices ∃ A' ∈ 𝒜, (∀ b ∈ E, ¬ ∃ X, A'.member X b) ∧ ∀ k, ∀ b ∉ E, (A.holds k b ↔ A'.holds k b) from
    this.imp fun _ h => ⟨h.1, h.2.1, fun p hp => h.2.2 _ _ (hS p hp)⟩
  clear hS
  induction E using Finset.induction_on with
  | empty => exact ⟨A, hA, by simp, fun _ _ _ => .rfl⟩
  | insert x E _ ih =>
    obtain ⟨A', hA', hn, hat⟩ := ih
    refine ⟨_, hc A' hA' x, fun b hb ⟨X, hm⟩ => ?_, fun k b hb => ?_⟩
    · exact hn b ((Finset.mem_insert.1 hb).resolve_left hm.2) ⟨X, hm.1⟩
    · simp only [Finset.mem_insert, not_or] at hb
      exact (hat k b hb.2).trans (unplace_holds_of_ne A' hb.1 k).symm

theorem unplace_closure_not_necessary : ∃ (𝒜 : Set Atoms) (b : ℕ), 𝒜.Finite ∧ (∃ A ∈ 𝒜, unplace A b ∉ 𝒜) ∧
    ∀ I q a, PossibleAnsWhere (Rule b) 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  let B : Atoms := ⟨fun _ _ => False, fun _ b => b = 0, fun _ _ _ => False, fun b _ _ => b = 0⟩
  refine ⟨{B, noAtoms}, 0, Set.toFinite _, ⟨B, .inl rfl, ?_⟩, rule_conservative_iff.2 fun A hA hp S hS =>
    ⟨noAtoms, .inr rfl, by simp [Placed, noAtoms], fun p hS' => ?_⟩⟩
  · rintro (h | h)
    · exact (h.symm ▸ (rfl : B.member 0 0) : (unplace B 0).member 0 0).2 rfl
    · exact (h ▸ (rfl : (unplace B 0).reaches 0 0 0) : noAtoms.reaches 0 0 0)
  · have := hS p hS'
    obtain rfl | rfl := hA <;> rcases p with ⟨_ | _, _⟩ <;> simp_all [Atoms.holds, noAtoms, B]

/-!
## Limits

* If the clause makes `b` exist under every supplier of the family, the question whether `b` exists has no possible
  answer *no* (`not_possible_no_of_forces_exists`).  One of the two suppliers of `Fsome`, with no description, already
  loses *no* under `Rule 0` (`Fsome_not_least`).
* `PlacedExists` can leave no answer at all, even though neither the question nor a constraint contains `exists_`, when
  a constraint invokes a law whose body does (`law_test_changes`).
-/

theorem not_possible_no_of_forces_exists {I : InputA} {p : Fml} {b : ℕ} (h : ∀ A ∈ 𝒜, ∀ W, R A W → W.ex b = true) :
    ¬ PossibleAnsWhere R 𝒜 I ⟨p, .exists_ b⟩ .no := by
  rintro ⟨A, hA, W, -, hr, he⟩
  unfold answerOfA at he
  have := h A hA W hr
  split at he <;> simp_all [fsemA]

theorem Fsome_not_least : T_in0.toAtoms ∈ Fsome.denote ∧
    PossibleAnsOver {T_in0.toAtoms} EffectivePlacement.I0 q0 .no ∧
    ¬ PossibleAnsWhere (Rule 0) {T_in0.toAtoms} EffectivePlacement.I0 q0 .no :=
  ⟨in0_mem, ⟨_, rfl, Wnone false, EffectivePlacement.adm_Wnone _ _, by rw [answer_q0]; rfl⟩,
    not_possible_no_of_forces_exists fun _ hA _ hr => hr (hA ▸ placed_Fsome _ in0_mem)⟩

theorem law_test_changes :
    let I : InputA := ⟨0, [], [], [], [.law 0 []], [⟨0, .not (.exists_ 7)⟩]⟩
    PossibleAnsOver {A0} I qTT .yes ∧ ∀ a, ¬ PossibleAnsWhere PlacedExists {A0} I qTT a := by
  intro I
  have hl (W : World) : fsemA A0 I.nDesc W I.laws [] (.law 0 []) ↔ ¬ W.ex 7 = true := by
    rw [fsemA]; change fsemA A0 0 W [] [] (.not (.exists_ 7)) ↔ _; simp [fsemA]
  refine ⟨⟨A0, rfl, Wnone false, ⟨fun d => ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp [InputA.candOf, Wnone, I]
  · simp [I]
  · rintro c hc; obtain rfl := List.mem_singleton.1 hc; simp [hl, Wnone]
  · simp [I]
  · simp [answerOfA, qTT, fsemA]
  · rintro a ⟨A, rfl, W, hW, hP, -⟩
    exact (hl W).1 (hW.cons _ (List.mem_singleton_self _)) (hP 0 7 ⟨rfl, rfl⟩)

end Cascade.Reference.Placement
