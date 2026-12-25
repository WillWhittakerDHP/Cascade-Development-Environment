import CascadeMemory.Inquiry.DisturbingTests.CertificateSearch

/-!
# When local certificates give an inquiry

Local certificates do not in general give a terminating inquiry (`LocalCertificates.locallyCertified_not_tree`).
They do for every target when any choice of finitely many readings at each law can be met by an inquiry that ends
inside one of the chosen cells (`FindsCells`, `FindsCells.exists_answers`). This holds when the joint record is compact
in the product of discrete spaces (`findsCells_of_isCompact`), when it is closed and there are countably many readings
(`findsCells_of_recordClosed`), and when, for each choice, one inquiry identifies the laws outside the chosen cells of
finitely many (`findsCells_of_finite`). The gentle family is of the last kind, with `0` the one law, for any gentle
currents as small as one likes (`Gentle.findsCells`).

Which inquiries answer a target depends only on the partition it cuts, not on the names of its values
(`exists_answers_comp_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance

namespace Tree
universe u v w x
variable {Θ : Type x} {D : Type u} {Ω : Type v} {Ans : Type w} {r : Θ → D → Ω} {F : Set Θ} {A : Set D}

theorem exists_answers_comp_iff [Nonempty Ans] {B : Type*} {q : Θ → Ans} {f : Ans → B} (hf : f.Injective) :
    (∃ T : Tree D Ω B, UsesOnly A T ∧ Answers r F (f ∘ q) T) ↔ ∃ T : Tree D Ω Ans, UsesOnly A T ∧ Answers r F q T := by
  constructor
  · rintro ⟨T, hT, h⟩
    exact ⟨T.map f.invFun, UsesOnly.bind (fun _ => by trivial) hT, fun θ hθ => by
      rw [Tree.map, run_bind, h θ hθ]; exact Function.leftInverse_invFun hf _⟩
  · rintro ⟨T, hT, h⟩
    exact ⟨T.map f, UsesOnly.bind (fun _ => by trivial) hT, fun θ hθ => by
      rw [Tree.map, run_bind, h θ hθ]; rfl⟩

/-- However finitely many allowed readings `S c` are chosen at each admitted law `c`, some inquiry returns at each
admitted law `θ` an admitted `c` with which `θ` agrees on `S c`. -/
def FindsCells (r : Θ → D → Ω) (F : Set Θ) (A : Set D) : Prop :=
  ∀ S : Θ → Finset D, (∀ c ∈ F, ↑(S c) ⊆ A) →
    ∃ T : Tree D Ω Θ, UsesOnly A T ∧ ∀ θ ∈ F, run r T θ ∈ F ∧ ∀ d ∈ S (run r T θ), r θ d = r (run r T θ) d

theorem FindsCells.exists_answers (h : FindsCells r F A) {q : Θ → Ans} (hq : LocallyCertified r F A q) :
    ∃ T : Tree D Ω Ans, UsesOnly A T ∧ Answers r F q T := by
  choose! S hS a ha using hq
  obtain ⟨T, hT, h⟩ := h S hS
  refine ⟨T.map q, UsesOnly.bind (fun _ => by trivial) hT, fun θ hθ => ?_⟩
  obtain ⟨hc, h⟩ := h θ hθ
  rw [Tree.map, run_bind, run, ha _ hc _ hc fun _ _ => rfl, ha _ hc θ hθ h]

theorem findsCells_of_finite
    (h : ∀ S : Θ → Finset D, (∀ c ∈ F, ↑(S c) ⊆ A) → ∃ P : Finset Θ, ↑P ⊆ F ∧ ∃ T : Tree D Ω Θ, UsesOnly A T ∧
      ∀ θ ∈ F, (∀ p ∈ P, ¬ ∀ d ∈ S p, r θ d = r p d) → run r T θ = θ) : FindsCells r F A := by
  classical
  intro S hS
  obtain ⟨P, hP, T₀, hT₀, h₀⟩ := h S hS
  suffices ∃ T : Tree D Ω Θ, UsesOnly A T ∧ ∀ θ, (run r T θ ∈ P ∧ ∀ d ∈ S (run r T θ), r θ d = r (run r T θ) d) ∨
      (∀ p ∈ P, ¬ ∀ d ∈ S p, r θ d = r p d) ∧ run r T θ = run r T₀ θ by
    obtain ⟨T, hT, h⟩ := this
    refine ⟨T, hT, fun θ hθ => (h θ).elim (fun h => ⟨hP h.1, h.2⟩) fun h => ?_⟩
    rw [h.2, h₀ θ hθ h.1]
    exact ⟨hθ, fun _ _ => rfl⟩
  clear h₀
  induction P using Finset.induction with
  | empty => exact ⟨T₀, hT₀, fun θ => .inr ⟨by simp, rfl⟩⟩
  | insert p P _ ih =>
    obtain ⟨T, hT, h⟩ := ih fun _ hc => hP (by simp_all)
    refine ⟨(ofList (S p).toList id).bind fun os => if os = (S p).toList.map (r p) then done p else T,
      (usesOnly_ofList _ _ fun d hd => hS p (hP (by simp)) (by simpa using hd)).bind fun os => ?_, fun θ => ?_⟩
    · split
      exacts [trivial, hT]
    · have hp : (S p).toList.map (r θ) = (S p).toList.map (r p) ↔ ∀ d ∈ S p, r θ d = r p d := by simp
      rw [run_bind, run_ofList, id]
      split
      · next hag => rw [hp] at hag; exact .inl ⟨by simp [run], hag⟩
      · next hag =>
        rw [hp] at hag
        refine (h θ).imp (fun h => ⟨by simp [h.1], h.2⟩) fun h => ⟨?_, h.2⟩
        exact (Finset.forall_mem_insert _ _ _).2 ⟨hag, h.1⟩

theorem findsCells_of_isCompact [Nonempty Θ] [TopologicalSpace Ω] [DiscreteTopology Ω]
    (hc : IsCompact ((fun θ (d : A) => r θ d) '' F)) : FindsCells r F A := by
  classical
  refine findsCells_of_finite fun S hS => ?_
  obtain ⟨P, hP⟩ := hc.elim_finite_subcover (fun c : F => {f : A → Ω | ∀ d : A, (d : D) ∈ S c → f d = r c d})
    (fun c => by
      have : {f : A → Ω | ∀ d : A, (d : D) ∈ S c → f d = r c d} =
          Set.pi (Subtype.val ⁻¹' (S c : Set D)) fun d => {r c d} := by ext; simp [Set.mem_pi]
      rw [this]
      exact isOpen_set_pi ((S c).finite_toSet.preimage Subtype.val_injective.injOn) fun _ _ => isOpen_discrete _)
    (by rintro _ ⟨c, hc, rfl⟩; exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, fun _ _ => rfl⟩)
  refine ⟨P.image Subtype.val, by simp, done (Classical.arbitrary Θ), trivial, fun θ hθ h => ?_⟩
  obtain ⟨c, hcP, hc⟩ := Set.mem_iUnion₂.1 (hP ⟨θ, hθ, rfl⟩)
  exact (h c (Finset.mem_image_of_mem _ hcP) fun d hd => hc ⟨d, hS c c.2 hd⟩ hd).elim

/-- The joint record of `F` over `A` is closed in the product of discrete spaces: readings whose every finite part
some admitted law gives are given by an admitted law. -/
def RecordClosed (r : Θ → D → Ω) (F : Set Θ) (A : Set D) : Prop :=
  ∀ p : D → Ω, (∀ S : Finset D, ↑S ⊆ A → ∃ θ ∈ F, ∀ d ∈ S, r θ d = p d) → ∃ θ ∈ F, ∀ d ∈ A, r θ d = p d

theorem findsCells_of_recordClosed [Nonempty Θ] (hA : A.Countable) (hc : RecordClosed r F A) : FindsCells r F A := by
  classical
  intro S hS
  let Win (c : Set Θ) := ∃ T : Tree D Ω Θ, UsesOnly A T ∧
    ∀ θ ∈ c, run r T θ ∈ F ∧ ∀ d ∈ S (run r T θ), r θ d = r (run r T θ) d
  by_contra hF
  have hne : ∀ c, ¬ Win c → c.Nonempty := fun c h => Set.nonempty_iff_ne_empty.2 fun e =>
    h ⟨done (Classical.arbitrary Θ), trivial, by simp [e]⟩
  obtain rfl | hA0 := A.eq_empty_or_nonempty
  · obtain ⟨c, hcF⟩ := hne F hF
    exact hF ⟨done c, trivial, fun θ _ => ⟨hcF, fun d hd => (hS c hcF hd).elim⟩⟩
  obtain ⟨a, rfl⟩ := hA.exists_eq_range hA0
  have step : ∀ (c : {c // ¬ Win c}) n, ∃ o, ¬ Win {θ ∈ c.1 | r θ (a n) = o} := fun c n => by
    by_contra! h
    choose T hT h using h
    exact c.2 ⟨ask (a n) T, ⟨⟨n, rfl⟩, hT⟩, fun θ hθ => h _ θ ⟨hθ, rfl⟩⟩
  choose o ho using step
  let c : ℕ → {c // ¬ Win c} := fun n => n.rec ⟨F, hF⟩ fun n c => ⟨_, ho c n⟩
  have hsub : ∀ n, ∀ θ ∈ (c n).1, θ ∈ F ∧ ∀ m < n, r θ (a m) = o (c m) m := fun n => by
    induction n with
    | zero => exact fun θ hθ => ⟨hθ, by simp⟩
    | succ n ih =>
      intro θ hθ
      refine ⟨(ih θ hθ.1).1, fun m hm => ?_⟩
      obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
      exacts [(ih θ hθ.1).2 m h, hθ.2]
  choose θ hθ using fun n => hne _ (c n).2
  choose! i hi using fun (d : D) (hd : d ∈ Set.range a) => hd
  have bound : ∀ s : Finset D, ↑s ⊆ Set.range a → ∀ d ∈ s, i d < s.sup i + 1 := fun s _ d hd =>
    Nat.lt_succ_of_le (Finset.le_sup hd)
  obtain ⟨t, ht, h⟩ := hc (fun d => o (c (i d)) (i d)) fun s hs => ⟨θ (s.sup i + 1), (hsub _ _ (hθ _)).1, fun d hd => by
    simpa [hi d (hs hd)] using (hsub _ _ (hθ _)).2 _ (bound s hs d hd)⟩
  refine (c ((S t).sup i + 1)).2 ⟨done t, trivial, fun θ' hθ' => ⟨ht, fun d hd => ?_⟩⟩
  have := (hsub _ _ hθ').2 _ (bound _ (hS t ht) d hd)
  rw [hi d (hS t ht hd)] at this
  exact this.trans (h d (hS t ht hd)).symm

end Tree

namespace Gentle
open Set BoundedDisturbance.Tree

variable {A : Set ℝ}

theorem findsCells (hA : A ⊆ gentle) (h0 : ∀ ε > 0, ∃ i ∈ A, i < ε) : FindsCells V admitted A := by
  refine findsCells_of_finite fun S hS => ⟨{0}, by simp [admitted], ?_⟩
  have hS0 := hS 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨m, hm0, -, hm⟩ := exists_pos_lower_bound (S 0).toList fun d hd => (hA (hS0 (by simpa using hd))).1
  obtain ⟨i, hi, him⟩ := h0 m hm0
  refine ⟨ask i fun o => done (Gentle.decode i o), ⟨hi, fun _ => trivial⟩, fun θ _ h => ?_⟩
  refine decode_high (hA hi).2 (him.trans (lt_of_not_ge fun hle => h 0 (by simp) fun d hd => ?_))
  exact collapse (hA (hS0 hd)).1.le (hA (hS0 hd)).2 (hle.trans (hm d (by simpa using hd)))

theorem classification_of_small (hA : A ⊆ gentle) (h0 : ∀ ε > 0, ∃ i ∈ A, i < ε) {Ans : Type*} (q : ℝ → Ans) :
    (∃ T : Tree ℝ ℝ Ans, UsesOnly A T ∧ Answers V admitted q T) ↔ ∃ δ > 0, ∀ θ ∈ Icc 0 δ, q θ = q 0 := by
  refine ⟨fun ⟨T, hT, h⟩ => const_of_tree (hT.mono hA) h, fun ⟨δ, hδ, hq⟩ => ?_⟩
  obtain ⟨i, hi, hlt⟩ := h0 δ hδ
  have := one_reading_of_const (δ := i) fun θ hθ => hq θ ⟨hθ.1, hθ.2.trans hlt.le⟩
  rw [min_eq_left (hA hi).2] at this
  exact ⟨ask i fun o => done (q (Gentle.decode i o)), ⟨hi, fun _ => trivial⟩, this⟩

theorem recordClosed (hA : A ⊆ gentle) : RecordClosed V admitted A := by
  intro p hp
  by_cases h : ∃ i ∈ A, p i ≠ 6 - i
  · obtain ⟨i, hi, hne⟩ := h
    have key : ∀ θ, V θ i = p i → θ = Gentle.decode i (p i) := fun θ h => by
      rw [← h, decode_high (hA hi).2 (lt_of_not_ge fun hle => hne ?_)]
      rw [← h, V_of_le_one (hA hi).2, max_eq_right (by linarith), add_zero]
    obtain ⟨θ, hθ, h⟩ := hp {i} (by simpa using hi)
    refine ⟨θ, hθ, fun j hj => ?_⟩
    obtain ⟨θ', _, h'⟩ := hp {i, j} (by simp [Set.insert_subset_iff, hi, hj])
    rw [key θ (h i (by simp)), ← key θ' (h' i (by simp))]
    exact h' j (by simp)
  · push Not at h
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun d hd => ?_⟩
    rw [h d hd, V_of_le_one (hA hd).2, max_eq_right (by linarith [(hA hd).1]), add_zero]

theorem exists_injOn_of_finite {P : Set ℝ} (hP : P.Finite) (hF : P ⊆ admitted) :
    ∃ i ∈ gentle, Set.InjOn (fun θ => V θ i) P := by
  classical
  obtain ⟨m, hm0, hm1, hm⟩ := exists_pos_lower_bound (hP.toFinset.filter (0 < ·)).toList (by simp)
  refine ⟨m / 2, ⟨by linarith, by linarith⟩, Set.LeftInvOn.injOn (f₁' := Gentle.decode (m / 2)) fun θ hθ => ?_⟩
  obtain h | h := (hF hθ).1.eq_or_lt
  · rw [← h]; exact decode_low (by linarith) (by linarith)
  · exact decode_high (by linarith) (by linarith [hm θ (by simp [hθ, h])])

end Gentle
end Cascade.Inquiry.DisturbingTests.BoundedDisturbance
