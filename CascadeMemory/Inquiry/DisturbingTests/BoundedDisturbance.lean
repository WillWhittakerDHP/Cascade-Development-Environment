import Mathlib

/-!
# Bounded disturbance: adaptive terminating inquiries and the gentle family

* `BoundedDisturbance.Tree`: adaptive terminating inquiries as decision trees over arbitrary types. An inquiry that
  answers a target gives a finite certificate at each admitted law (`Tree.certificate_path`,
  `Tree.locallyCertified_of_answers`), and a uniform certificate gives a non-adaptive inquiry
  (`Tree.answers_of_uniform_certificate`).  An inquiry can be continued according to its answer (`Tree.bind`), and
  replacing its answers is the case where it is not continued (`Tree.map`).
* `BoundedDisturbance.Gentle`: the gentle family `V θ i = 6 - i + (θ - i)₊ - θ (i - 1)₊` over `θ ∈ [0,1]`. One strong
  reading gives the unloaded value (`strong_answers`). Gentle readings separate any two laws (`separated`) and bracket
  the unloaded value within any error (`approx`), but no gentle inquiry answers it (`U_not_answerable`), though they
  identify it in the limit (`U_identify_in_limit`). A question is answered by a gentle inquiry iff it is constant near
  `0` (`classification`), iff one gentle reading answers it (`tree_iff_one_reading`), iff it is locally certified
  (`locallyCertified_iff`), although the profiles are not compact in the product of discrete spaces
  (`profile_not_compact`). In the untied family readings at strong currents do not determine the unloaded value
  (`untied_not_determined`).
* `BoundedDisturbance.Affine`: the affine source `V I = E - R I`. Two readings at distinct currents determine it
  (`two_readings_determine`). One reading at a nonzero current does not determine `E` (`one_reading_not_determine`),
  and the reading at zero is `E` (`reading_at_zero`).
-/

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance

universe u v w x

/-- An adaptive terminating inquiry: either answer, or apply disturbance `d` and continue
according to the reading. Every run terminates by construction. -/
inductive Tree (D : Type u) (Ω : Type v) (Ans : Type w) : Type (max u v w) where
  | done : Ans → Tree D Ω Ans
  | ask : D → (Ω → Tree D Ω Ans) → Tree D Ω Ans

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree
universe u v w x

variable {Θ : Type x} {D : Type u} {Ω : Type v} {Ans : Type w}

/-- The answer returned by running the inquiry on the subject `θ`. Readings are exact, and the subject's one law
`r θ` stays fixed throughout the inquiry. -/
def run (r : Θ → D → Ω) : Tree D Ω Ans → Θ → Ans
  | done a, _ => a
  | ask d k, θ => run r (k (r θ d)) θ

/-- The disturbances applied along the run on `θ`, in order. -/
def path (r : Θ → D → Ω) : Tree D Ω Ans → Θ → List D
  | done _, _ => []
  | ask d k, θ => d :: path r (k (r θ d)) θ

/-- The inquiry asks only disturbances in `A` (at every node, reachable or not). -/
def UsesOnly (A : Set D) : Tree D Ω Ans → Prop
  | done _ => True
  | ask d k => d ∈ A ∧ ∀ o, UsesOnly A (k o)

/-- The inquiry answers `q` on the admitted set `F`. -/
def Answers (r : Θ → D → Ω) (F : Set Θ) (q : Θ → Ans) (T : Tree D Ω Ans) : Prop :=
  ∀ θ ∈ F, run r T θ = q θ

/-- The inquiry asks only disturbances in `A`, and at most `n` of them along any branch. -/
def Within (A : Set D) : Tree D Ω Ans → ℕ → Prop
  | done _, _ => True
  | ask _ _, 0 => False
  | ask d k, n + 1 => d ∈ A ∧ ∀ o, (k o).Within A n

theorem length_path_le {r : Θ → D → Ω} {A : Set D} :
    ∀ {T : Tree D Ω Ans} {n : ℕ}, T.Within A n → ∀ θ, (path r T θ).length ≤ n
  | done _, _, _, _ => Nat.zero_le _
  | ask _ _, 0, h, _ => h.elim
  | ask _ _, _ + 1, h, θ => Nat.succ_le_succ (length_path_le (h.2 _) θ)

/-- Continue with the inquiry `f` assigns to the first one's answer. -/
def bind {B : Type*} : Tree D Ω Ans → (Ans → Tree D Ω B) → Tree D Ω B
  | done a, f => f a
  | ask d k, f => ask d fun o => (k o).bind f

theorem run_bind {r : Θ → D → Ω} {B : Type*} (f : Ans → Tree D Ω B) (θ : Θ) :
    ∀ T : Tree D Ω Ans, run r (T.bind f) θ = run r (f (run r T θ)) θ
  | done _ => rfl
  | ask d k => run_bind f θ (k (r θ d))

theorem UsesOnly.bind {A : Set D} {B : Type*} {f : Ans → Tree D Ω B} (hf : ∀ a, UsesOnly A (f a)) :
    ∀ {T : Tree D Ω Ans}, UsesOnly A T → UsesOnly A (T.bind f)
  | done a, _ => hf a
  | ask _ _, h => ⟨h.1, fun o => (h.2 o).bind hf⟩

/-- The inquiry with each answer `a` replaced by `f a`. -/
def map {B : Type*} (f : Ans → B) (T : Tree D Ω Ans) : Tree D Ω B := T.bind fun a => done (f a)

theorem map_id : ∀ T : Tree D Ω Ans, T.map id = T
  | done _ => rfl
  | ask d k => congrArg (ask d) (funext fun o => map_id (k o))

theorem path_subset {r : Θ → D → Ω} {A : Set D} :
    ∀ {T : Tree D Ω Ans}, UsesOnly A T → ∀ θ, ∀ d ∈ path r T θ, d ∈ A
  | done _, _, _, d, hd => by simp [path] at hd
  | ask d' k, h, θ, d, hd => by
      simp only [path, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact h.1
      · exact path_subset (h.2 _) θ d hd

theorem run_eq_of_agree (r : Θ → D → Ω) :
    ∀ (T : Tree D Ω Ans) {θ θ' : Θ}, (∀ d ∈ path r T θ, r θ' d = r θ d) →
      run r T θ' = run r T θ ∧ path r T θ' = path r T θ
  | done _, _, _, _ => ⟨rfl, rfl⟩
  | ask d k, θ, θ', h => by
      have hd : r θ' d = r θ d := h d (by simp [path])
      have ih := run_eq_of_agree r (k (r θ d)) (θ := θ) (θ' := θ')
        (fun e he => h e (by simp [path, he]))
      refine ⟨?_, ?_⟩
      · simp only [run, hd]; exact ih.1
      · simp only [path, hd]; rw [ih.2]

theorem certificate_path {r : Θ → D → Ω} {F : Set Θ} {q : Θ → Ans} {A : Set D}
    {T : Tree D Ω Ans} (hA : UsesOnly A T) (hT : Answers r F q T) {θ : Θ} (hθ : θ ∈ F) :
    (∀ d ∈ path r T θ, d ∈ A) ∧
      ∀ θ' ∈ F, (∀ d ∈ path r T θ, r θ' d = r θ d) → q θ' = q θ := by
  refine ⟨path_subset hA θ, ?_⟩
  intro θ' hθ' hagree
  rw [← hT θ' hθ', ← hT θ hθ]
  exact (run_eq_of_agree r T hagree).1

/-- Each admitted law has finitely many readings in `A` that fix the target. This is `Choice.Transversal.Compactness`'s
`LocallyCertified` for the question "which value has `q`?" (`locallyCertified_mentionSome_iff` there), with tests
`t d θ := r θ d`, over arbitrary universes. -/
def LocallyCertified (r : Θ → D → Ω) (F : Set Θ) (A : Set D) (q : Θ → Ans) : Prop :=
  ∀ θ ∈ F, ∃ S : Finset D, ↑S ⊆ A ∧ ∃ a, ∀ θ' ∈ F, (∀ d ∈ S, r θ' d = r θ d) → q θ' = a

theorem locallyCertified_of_answers {r : Θ → D → Ω} {F : Set Θ} {q : Θ → Ans} {A : Set D}
    {T : Tree D Ω Ans} (hA : UsesOnly A T) (hT : Answers r F q T) : LocallyCertified r F A q := by
  classical
  intro θ hθ
  obtain ⟨h1, h2⟩ := certificate_path hA hT hθ
  exact ⟨(path r T θ).toFinset, fun d hd => h1 d (List.mem_toFinset.mp hd), q θ,
    fun θ' hθ' hag => h2 θ' hθ' (fun d hd => hag d (List.mem_toFinset.mpr hd))⟩

/-- The non-adaptive inquiry asking the disturbances of `S` in order, then answering `f` of the
transcript. -/
def ofList : List D → (List Ω → Ans) → Tree D Ω Ans
  | [], f => done (f [])
  | d :: S, f => Tree.ask d (fun o => ofList S (fun os => f (o :: os)))

theorem run_ofList (r : Θ → D → Ω) :
    ∀ (S : List D) (f : List Ω → Ans) (θ : Θ), run r (ofList S f) θ = f (S.map (r θ))
  | [], f, θ => rfl
  | d :: S, f, θ => by simp [ofList, run, run_ofList r S]

theorem usesOnly_ofList {A : Set D} :
    ∀ (S : List D) (f : List Ω → Ans), (∀ d ∈ S, d ∈ A) → UsesOnly A (ofList S f)
  | [], f, _ => by simp [ofList, UsesOnly]
  | d :: S, f, h => by
      simp only [ofList, UsesOnly]
      exact ⟨h d (by simp), fun o => usesOnly_ofList S _ (fun e he => h e (by simp [he]))⟩

theorem answers_of_uniform_certificate [Nonempty Ans] {r : Θ → D → Ω} {F : Set Θ}
    {q : Θ → Ans} {A : Set D} (S : List D) (hSA : ∀ d ∈ S, d ∈ A)
    (hS : ∀ θ ∈ F, ∀ θ' ∈ F, (∀ d ∈ S, r θ' d = r θ d) → q θ' = q θ) :
    ∃ T : Tree D Ω Ans, UsesOnly A T ∧ Answers r F q T := by
  classical
  let f : List Ω → Ans := fun os =>
    if h : ∃ θ ∈ F, S.map (r θ) = os then q h.choose else Classical.arbitrary Ans
  refine ⟨ofList S f, usesOnly_ofList S f hSA, ?_⟩
  intro θ hθ
  rw [run_ofList]
  have hex : ∃ θ' ∈ F, S.map (r θ') = S.map (r θ) := ⟨θ, hθ, rfl⟩
  show (if h : ∃ θ' ∈ F, S.map (r θ') = S.map (r θ) then q h.choose
    else Classical.arbitrary Ans) = q θ
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  symm
  exact hS _ h1 θ hθ (fun d hd => (List.map_eq_map_iff.mp h2 d hd).symm)

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree

/-! ## The gentle family -/

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Gentle
universe u v w x

open Set Tree

/-- The gentle family `V θ i = 6 - i + (θ - i)₊ - θ (i - 1)₊`, in normalized units. -/
noncomputable def V (θ i : ℝ) : ℝ := 6 - i + max (θ - i) 0 - θ * max (i - 1) 0

/-- The unloaded value. -/
noncomputable def U (θ : ℝ) : ℝ := V θ 0

/-- Gentle disturbances `0 < i ≤ 1`. -/
def gentle : Set ℝ := Ioc 0 1

/-- Admitted parameters `θ ∈ [0,1]`. -/
def admitted : Set ℝ := Icc 0 1

theorem U_eq {θ : ℝ} (h : 0 ≤ θ) : U θ = 6 + θ := by
  unfold U V
  rw [max_eq_left (by linarith), max_eq_right (by norm_num)]
  ring

theorem V_of_le_one {θ i : ℝ} (hi : i ≤ 1) : V θ i = 6 - i + max (θ - i) 0 := by
  unfold V
  rw [max_eq_right (show i - 1 ≤ 0 by linarith)]
  ring

theorem V_two {θ : ℝ} (h : θ ≤ 2) : V θ 2 = 4 - θ := by
  unfold V
  rw [max_eq_right (by linarith), max_eq_left (by norm_num)]
  ring

theorem U_eq_of_strong {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : U θ = 10 - V θ 2 := by
  rw [U_eq h0, V_two h2]; ring

theorem strong_answers :
    UsesOnly ({2} : Set ℝ) (Tree.ask 2 (fun o => done (10 - o)) : Tree ℝ ℝ ℝ) ∧
      Answers V admitted U (Tree.ask 2 (fun o => done (10 - o)) : Tree ℝ ℝ ℝ) := by
  refine ⟨⟨rfl, fun _ => trivial⟩, ?_⟩
  intro θ hθ
  simp only [run]
  rw [U_eq_of_strong hθ.1 (by linarith [hθ.2])]

theorem sep_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (a + b) / 2 ∈ gentle ∧ V a ((a + b) / 2) ≠ V b ((a + b) / 2) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [V_of_le_one (by linarith), V_of_le_one (by linarith),
    max_eq_right (by linarith), max_eq_left (by linarith)]
  intro h; linarith

theorem separated {θ θ' : ℝ} (hθ : θ ∈ admitted) (hθ' : θ' ∈ admitted) (hne : θ ≠ θ') :
    ∃ i ∈ gentle, V θ i ≠ V θ' i := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, (sep_aux hθ.1 h hθ'.2).1, (sep_aux hθ.1 h hθ'.2).2⟩
  · refine ⟨(θ' + θ) / 2, (sep_aux hθ'.1 h hθ.2).1, fun e => (sep_aux hθ'.1 h hθ.2).2 e.symm⟩

theorem bracket {θ i : ℝ} (hθ : 0 ≤ θ) (hi0 : 0 ≤ i) (hi1 : i ≤ 1) :
    V θ i + i ≤ U θ ∧ U θ ≤ V θ i + 2 * i := by
  rw [V_of_le_one hi1, U_eq hθ]
  have h1 : max (θ - i) 0 ≤ θ := max_le (by linarith) hθ
  have h2 : θ - i ≤ max (θ - i) 0 := le_max_left _ _
  constructor <;> linarith

theorem approx (ε : ℝ) (hε : 0 < ε) :
    ∃ i ∈ gentle, ∃ g : ℝ → ℝ, ∀ θ ∈ admitted, |U θ - g (V θ i)| ≤ ε := by
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun o => o + min ε 1, ?_⟩
  intro θ hθ
  have hb := bracket hθ.1 (le_of_lt (lt_min hε one_pos)) (min_le_right ε 1)
  have hm : min ε 1 ≤ ε := min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

theorem collapse {θ i : ℝ} (hi0 : 0 ≤ i) (hi1 : i ≤ 1) (h : θ ≤ i) : V θ i = V 0 i := by
  rw [V_of_le_one hi1, V_of_le_one hi1, max_eq_right (by linarith), max_eq_right (by linarith)]

theorem V_eq_iff {θ θ' i : ℝ} (h : θ < θ') (hi : i ≤ 1) : V θ i = V θ' i ↔ θ' ≤ i := by
  rw [V_of_le_one hi, V_of_le_one hi, add_right_inj]
  refine ⟨fun e => ?_, fun e => by rw [max_eq_right (by linarith), max_eq_right (by linarith)]⟩
  by_contra hc
  push Not at hc
  rw [max_eq_left (by linarith : 0 ≤ θ' - i)] at e
  rcases max_choice (θ - i) 0 with h' | h' <;> linarith

theorem run_collapse {Ans : Type*} {T : Tree ℝ ℝ Ans} (hT : UsesOnly gentle T) {θ : ℝ}
    (hθ : ∀ d ∈ path V T 0, θ ≤ d) : run V T θ = run V T 0 ∧ path V T θ = path V T 0 :=
  run_eq_of_agree V T fun d hd =>
    collapse (path_subset hT 0 d hd).1.le (path_subset hT 0 d hd).2 (hθ d hd)

theorem exists_pos_lower_bound :
    ∀ (l : List ℝ), (∀ d ∈ l, 0 < d) → ∃ m, 0 < m ∧ m ≤ 1 ∧ ∀ d ∈ l, m ≤ d
  | [], _ => ⟨1, one_pos, le_rfl, by simp⟩
  | a :: l, h => by
      obtain ⟨m, hm0, hm1, hml⟩ := exists_pos_lower_bound l (fun d hd => h d (by simp [hd]))
      refine ⟨min a m, lt_min (h a (by simp)) hm0, (min_le_right _ _).trans hm1, ?_⟩
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hml d hd)

theorem collapse_interval {Ans : Type*} {T : Tree ℝ ℝ Ans} (hT : UsesOnly gentle T) :
    ∃ m, 0 < m ∧ m ≤ 1 ∧ ∀ θ, θ ≤ m → run V T θ = run V T 0 ∧ path V T θ = path V T 0 := by
  obtain ⟨m, hm0, hm1, hml⟩ :=
    exists_pos_lower_bound (path V T 0) (fun d hd => (path_subset hT 0 d hd).1)
  exact ⟨m, hm0, hm1, fun θ hθ => run_collapse hT (fun d hd => hθ.trans (hml d hd))⟩

/-- Decoding a gentle reading at `i`: `0` if the reading is the collapsed value `6 - i`,
otherwise the exact `θ`. -/
noncomputable def decode (i o : ℝ) : ℝ := if o = 6 - i then 0 else o - 6 + 2 * i

theorem decode_low {θ i : ℝ} (hi1 : i ≤ 1) (h : θ ≤ i) : Gentle.decode i (V θ i) = 0 := by
  unfold Gentle.decode
  rw [V_of_le_one hi1, max_eq_right (by linarith)]
  simp

theorem decode_high {θ i : ℝ} (hi1 : i ≤ 1) (h : i < θ) : Gentle.decode i (V θ i) = θ := by
  unfold Gentle.decode
  rw [V_of_le_one hi1, max_eq_left (by linarith), ite_eq_right (by intro e; linarith)]
  ring

theorem one_reading_of_const {Ans : Type*} {q : ℝ → Ans} {δ : ℝ}
    (hq : ∀ θ ∈ Icc 0 δ, q θ = q 0) : ∀ θ ∈ admitted, q (Gentle.decode (min δ 1) (V θ (min δ 1))) = q θ := by
  intro θ hθ
  rcases le_or_gt θ (min δ 1) with h | h
  · rw [decode_low (min_le_right _ _) h]
    exact (hq θ ⟨hθ.1, h.trans (min_le_left _ _)⟩).symm
  · rw [decode_high (min_le_right _ _) h]

theorem tree_of_const {Ans : Type*} {q : ℝ → Ans} {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ θ ∈ Icc 0 δ, q θ = q 0) :
    UsesOnly gentle (Tree.ask (min δ 1) (fun o => done (q (Gentle.decode (min δ 1) o))) : Tree ℝ ℝ Ans) ∧
      Answers V admitted q (Tree.ask (min δ 1) (fun o => done (q (Gentle.decode (min δ 1) o))) : Tree ℝ ℝ Ans) :=
  ⟨⟨⟨lt_min hδ one_pos, min_le_right _ _⟩, fun _ => trivial⟩,
    fun θ hθ => one_reading_of_const hq θ hθ⟩

theorem const_of_tree {Ans : Type*} {q : ℝ → Ans} {T : Tree ℝ ℝ Ans} (hT : UsesOnly gentle T)
    (hA : Answers V admitted q T) : ∃ δ > 0, ∀ θ ∈ Icc 0 δ, q θ = q 0 := by
  obtain ⟨m, hm0, hm1, hm⟩ := collapse_interval hT
  refine ⟨m, hm0, fun θ hθ => ?_⟩
  rw [← hA θ ⟨hθ.1, hθ.2.trans hm1⟩, ← hA 0 ⟨le_rfl, zero_le_one⟩]
  exact (hm θ hθ.2).1

theorem classification {Ans : Type*} (q : ℝ → Ans) :
    (∃ T : Tree ℝ ℝ Ans, UsesOnly gentle T ∧ Answers V admitted q T) ↔
      ∃ δ > 0, ∀ θ ∈ Icc 0 δ, q θ = q 0 :=
  ⟨fun ⟨_, hT, hA⟩ => const_of_tree hT hA, fun ⟨_, hδ, hq⟩ => ⟨_, tree_of_const hδ hq⟩⟩

theorem tree_iff_one_reading {Ans : Type*} (q : ℝ → Ans) :
    (∃ T : Tree ℝ ℝ Ans, UsesOnly gentle T ∧ Answers V admitted q T) ↔
      ∃ i ∈ gentle, ∃ f : ℝ → Ans, ∀ θ ∈ admitted, f (V θ i) = q θ := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hq⟩ := (classification q).mp h
    exact ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun o => q (Gentle.decode (min δ 1) o),
      one_reading_of_const hq⟩
  · rintro ⟨i, hi, f, hf⟩
    exact ⟨Tree.ask i (fun o => done (f o)), ⟨hi, fun _ => trivial⟩, fun θ hθ => hf θ hθ⟩

theorem locallyCertified_iff {Ans : Type*} (q : ℝ → Ans) :
    LocallyCertified V admitted gentle q ↔ ∃ δ > 0, ∀ θ ∈ Icc 0 δ, q θ = q 0 := by
  constructor
  · intro h
    obtain ⟨S, hS, a, ha⟩ := h 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨m, hm0, hm1, hml⟩ := exists_pos_lower_bound S.toList
      (fun d hd => (hS (Finset.mem_coe.mpr (Finset.mem_toList.mp hd))).1)
    have hag : ∀ θ' ∈ Icc 0 m, ∀ d ∈ S, V θ' d = V 0 d := fun θ' hθ' d hd =>
      collapse (hS (Finset.mem_coe.mpr hd)).1.le (hS (Finset.mem_coe.mpr hd)).2
        (hθ'.2.trans (hml d (Finset.mem_toList.mpr hd)))
    refine ⟨m, hm0, fun θ hθ => ?_⟩
    rw [ha θ ⟨hθ.1, hθ.2.trans hm1⟩ (hag θ hθ), ha 0 ⟨le_rfl, zero_le_one⟩ (hag 0 ⟨le_rfl, hm0.le⟩)]
  · intro h
    obtain ⟨T, hT, hA⟩ := (classification q).mpr h
    exact locallyCertified_of_answers hT hA

theorem profile_not_compact {A : Set ℝ} {i : ℝ} (hi : i ∈ A) (h0 : 0 ≤ i) (h1 : i < 1) :
    let t : TopologicalSpace (A → ℝ) := ⨅ a, .induced (fun f => f a) ⊥
    ¬ IsCompact ((fun θ (i : A) => V θ i) '' admitted) := by
  intro t hc
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  have hfin := (hc.image (continuous_apply (⟨i, hi⟩ : A))).finite_of_discrete
  refine (Set.Ioc_infinite h1).mono (fun θ hθ => ?_) (hfin.image (Gentle.decode i))
  exact ⟨_, ⟨_, ⟨θ, ⟨h0.trans hθ.1.le, hθ.2⟩, rfl⟩, rfl⟩, decode_high h1.le hθ.1⟩

theorem U_not_answerable : ¬ ∃ T : Tree ℝ ℝ ℝ, UsesOnly gentle T ∧ Answers V admitted U T := by
  rw [classification]
  rintro ⟨δ, hδ, hq⟩
  have h := hq (min δ 1) ⟨(lt_min hδ one_pos).le, min_le_left _ _⟩
  rw [U_eq (lt_min hδ one_pos).le, U_eq le_rfl] at h
  linarith [lt_min hδ one_pos]

/-- At `θ = 1/2`, the reading at `i = 1/4` is `6` and decodes to `1/2`;
the reading at `i = 3/4` is the collapsed value `6 - 3/4` and decodes to `0`. -/
example : V (1/2) (1/4) = 6 ∧ Gentle.decode (1/4) (V (1/2) (1/4)) = 1/2 ∧
    Gentle.decode (3/4) (V (1/2) (3/4)) = 0 := by
  refine ⟨?_, decode_high (by norm_num) (by norm_num), decode_low (by norm_num) (by norm_num)⟩
  rw [V_of_le_one (by norm_num), max_eq_left (by norm_num)]; norm_num

theorem le_half_answerable :
    ∃ T : Tree ℝ ℝ Prop, UsesOnly gentle T ∧ Answers V admitted (fun θ => θ ≤ 1/2) T := by
  rw [classification]
  refine ⟨1/2, by norm_num, fun θ hθ => ?_⟩
  simp only [eq_iff_iff]
  constructor <;> intro _ <;> linarith [hθ.2]

theorem isZero_not_answerable :
    ¬ ∃ T : Tree ℝ ℝ Prop, UsesOnly gentle T ∧ Answers V admitted (fun θ => θ = 0) T := by
  rw [classification]
  rintro ⟨δ, hδ, hq⟩
  have h := hq δ ⟨hδ.le, le_rfl⟩
  simp only [eq_iff_iff, iff_true] at h
  linarith

theorem separation_not_sufficient_abstract :
    ¬ ∀ (r : ℝ → ℝ → ℝ) (F : Set ℝ) (A : Set ℝ) (q : ℝ → ℝ),
        (∀ θ ∈ F, ∀ θ' ∈ F, θ ≠ θ' → ∃ d ∈ A, r θ d ≠ r θ' d) →
          ∃ T : Tree ℝ ℝ ℝ, UsesOnly A T ∧ Answers r F q T := fun h =>
  U_not_answerable (h V admitted gentle U fun _ hθ _ hθ' hne => separated hθ hθ' hne)

/-! ### The untied family -/

/-- The untied family: the coefficient of `(i - 1)₊` is an independent `φ = p.2`. -/
noncomputable def W (p : ℝ × ℝ) (i : ℝ) : ℝ := 6 - i + max (p.1 - i) 0 - p.2 * max (i - 1) 0

/-- Admitted pairs `(θ, φ) ∈ [0,1]²`. -/
def admitted2 : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The unloaded value of the untied family. -/
noncomputable def U2 (p : ℝ × ℝ) : ℝ := W p 0

theorem W_tied (θ i : ℝ) : W (θ, θ) i = V θ i := by unfold W V; ring

theorem U2_eq {p : ℝ × ℝ} (h : 0 ≤ p.1) : U2 p = 6 + p.1 := by
  unfold U2 W
  rw [max_eq_left (by linarith), max_eq_right (by norm_num)]
  ring

theorem W_strong {p : ℝ × ℝ} (hp : p.1 ≤ 1) {i : ℝ} (hi : 1 ≤ i) :
    W p i = 6 - i - p.2 * (i - 1) := by
  unfold W
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem untied_not_determined (S : Set ℝ) (hS : S ⊆ Ici 1) :
    ¬ ∃ g : (S → ℝ) → ℝ, ∀ p ∈ admitted2, g (fun i => W p i) = U2 p := by
  rintro ⟨g, hg⟩
  have h0 := hg (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 := hg (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hfun : (fun i : S => W (1, 0) i) = (fun i : S => W (0, 0) i) := by
    funext i
    rw [W_strong (by norm_num) (hS i.2), W_strong (by norm_num) (hS i.2)]
  rw [hfun, h0, U2_eq (by norm_num), U2_eq (by norm_num)] at h1
  norm_num at h1

theorem untied_not_answerable :
    ¬ ∃ T : Tree ℝ ℝ ℝ, UsesOnly (Ici 1) T ∧ Answers W admitted2 U2 T := by
  rintro ⟨T, hT, hA⟩
  have h0 := hA (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h1 := hA (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hrun := (run_eq_of_agree W T (θ := ((0 : ℝ), (0 : ℝ))) (θ' := ((1 : ℝ), (0 : ℝ)))
    fun d hd => by
      have := path_subset hT _ d hd
      rw [W_strong (by norm_num) this, W_strong (by norm_num) this]).1
  rw [hrun, h0, U2_eq (by norm_num), U2_eq (by norm_num)] at h1
  norm_num at h1

/-! ### Identification in the limit -/

theorem inv_succ_mem (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem identify_in_limit {θ : ℝ} (hθ : θ ∈ admitted) :
    ∃ N : ℕ, ∀ n ≥ N, Gentle.decode (1 / ((n : ℝ) + 1)) (V θ (1 / ((n : ℝ) + 1))) = θ := by
  rcases hθ.1.eq_or_lt with h | h
  · subst h
    exact ⟨0, fun n _ => decode_low (inv_succ_mem n).2 (inv_succ_mem n).1.le⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt h
    refine ⟨N, fun n hn => decode_high (inv_succ_mem n).2 ?_⟩
    exact lt_of_le_of_lt (Nat.one_div_le_one_div hn) hN

theorem U_identify_in_limit {θ : ℝ} (hθ : θ ∈ admitted) :
    ∃ N : ℕ, ∀ n ≥ N, 6 + Gentle.decode (1 / ((n : ℝ) + 1)) (V θ (1 / ((n : ℝ) + 1))) = U θ := by
  obtain ⟨N, hN⟩ := identify_in_limit hθ
  exact ⟨N, fun n hn => by rw [hN n hn, U_eq hθ.1]⟩

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Gentle

/-! ## The affine source -/

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Affine
universe u v w x

variable {K : Type*} [Field K]

/-- The affine source law `V(I) = E - R I`. -/
def Vaff (E R I : K) : K := E - R * I

theorem two_readings_determine {E R E' R' I₁ I₂ : K} (hI : I₁ ≠ I₂)
    (h1 : Vaff E R I₁ = Vaff E' R' I₁) (h2 : Vaff E R I₂ = Vaff E' R' I₂) :
    E = E' ∧ R = R' := by
  unfold Vaff at h1 h2
  have hR : (R - R') * (I₂ - I₁) = 0 := by linear_combination h1 - h2
  have hR' : R = R' := by
    rcases mul_eq_zero.mp hR with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h).symm hI
  subst hR'
  exact ⟨by linear_combination h1, rfl⟩

theorem recover_E {E R I₁ I₂ : K} (hI : I₁ ≠ I₂) :
    E = Vaff E R I₁ + (Vaff E R I₁ - Vaff E R I₂) / (I₂ - I₁) * I₁ := by
  have h : I₂ - I₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  unfold Vaff
  field_simp
  ring

theorem one_reading_not_determine {I : K} (hI : I ≠ 0) :
    ∃ E R E' R' : K, Vaff E R I = Vaff E' R' I ∧ E ≠ E' :=
  ⟨0, 0, I, 1, by simp [Vaff], fun h => hI h.symm⟩

theorem reading_at_zero (E R : K) : Vaff E R 0 = E := by simp [Vaff]

end Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Affine
