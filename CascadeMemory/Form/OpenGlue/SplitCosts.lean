import Form.Witness
import CascadeMemory.Form.OpenGlue.SearchCosts

/-!
# The work of the split procedure

`Split.askLocal` answers a route question from two pieces of the top completion, two of the bottom, and the checks
`knownOK` and `resolved`.  Everything in it that evaluates a licence can be done once, before any question is asked:
`prepare` does so and counts (`prepare_snd_le`).  The two outside pieces are then summarized once for each bound on
length (`Prepared.summaries`), and each question is one or two searches (`Prepared.ask`), both counted in comparisons.
Doing all three for one question gives the outcome of `askLocal` (`run_fst`), and with `N` holders and known connections
plus one, and bound `ℓ`, it takes at most `81(ℓ+1)³N⁵` licences and comparisons (`run_snd_le`).

The inside piece costs one licence for every ordered pair of inner holders with a sealed-inside end, kept or not
(`topInOf_snd`).  If no pair is licensed the piece is empty and yet costs the square of the number of inner holders less
that of the interface ones (`topIn_eq_nil`), so no bound by the edges kept is true (`Unlicensed.counts`).

For `m` questions, separate runs repeat the preparation and the summaries `m` times, and the searches are the same
(`sum_run`).  Reusing the top's outside summary of one presentation for another, when the premise
`Split.outsideAgreeB` holds, leaves the outcome of each question and the comparisons its searches make unchanged
(`ask_reuse`).  Checking the licences of the premise again evaluates at least as many as building the piece afresh
(`rebuild_le_recheck`).

Not counted here are the tests that read the declarations.  `CheckCosts` counts `lic`, `wellDeclared`, `presOK`,
`knownOK` and `resolved` in primitive operations.  The sets of leaves below the endpoints, the class test on the
endpoints and the sides of the bottom's leaves are left out of both counts.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.SplitCosts
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open _root_.Form.Pres.Open.Split Cascade.TreeFamily SearchCosts

variable (σ : Split) (R : Pres)

/-! ## The inside piece -/

private theorem sum_pairs {α : Type} (q : α → Prop) [DecidablePred q] (L M : List α) :
    ((L.flatMap fun a => M.map fun c => (a, c)).map fun e => if q e.1 ∨ q e.2 then 1 else 0).sum +
      (L.filter (¬ q ·)).length * (M.filter (¬ q ·)).length = L.length * M.length := by
  have row (a : α) : ((M.map fun c => (a, c)).map fun e => if q e.1 ∨ q e.2 then 1 else 0).sum +
      (if q a then 0 else (M.filter (¬ q ·)).length) = M.length := by
    induction M with
    | nil => simp
    | cons c M ih =>
      by_cases ha : q a <;> by_cases hc : q c <;> simp [ha, hc] at ih ⊢ <;> omega
  induction L with
  | nil => simp
  | cons a L ih =>
    have := row a
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
    by_cases ha : q a <;> simp [ha] at this ih ⊢ <;> nlinarith

theorem topInOf_snd (t : List (ℕ × Side)) :
    (topInOf R t).2 + (faceOf t).length * (faceOf t).length = (innerOf t).length * (innerOf t).length := by
  have hf : (faceOf t).length = ((innerOf t).filter (¬ ·.2 = .ins)).length := by
    simp only [faceOf, innerOf, List.length_map, List.filter_filter]
    congr 2; funext a; cases a.2 <;> rfl
  rw [hf, ← sum_pairs (fun a : ℕ × Side => a.2 = .ins) (innerOf t) (innerOf t)]
  simp only [topInOf, filterCount_snd, apply_ite Prod.snd]

theorem topIn_eq_nil (h : ∀ a ∈ σ.innerH R, ∀ b ∈ σ.innerH R, R.lic (some a) (some b) = false) :
    σ.topIn R = [] ∧
      (σ.topInC R).2 + (σ.faceH R).length ^ 2 = (σ.sealTC R).2 + (σ.innerH R).length ^ 2 := by
  constructor
  · refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    obtain ⟨⟨h₁, h₂⟩, -, hl⟩ := (σ.topIn_iff R).1 he
    simp [h _ ((σ.innerH_iff R).2 h₁) _ ((σ.innerH_iff R).2 h₂)] at hl
  · have := topInOf_snd R (σ.sealTC R).1
    rw [show (innerOf (σ.sealTC R).1).length = _ from σ.innerOf_length R] at this
    rw [sq, sq, ← this, ← Nat.add_assoc]
    rfl

/-! ## The whole procedure -/

/-- `knownOK`, with the licences it evaluates: for each known connection, a search through the pairs of holders below
its ends that stops at the first licensed pair. -/
def knownC : Bool × ℕ :=
  let r := mapCount (fun e => anyCount (fun q : ℕ × ℕ => R.lic (some q.1) (some q.2))
    (R.holdersBelow e.1 ×ˢ R.holdersBelow e.2)) R.known
  (r.1.all id, r.2)

/-- `resolved`, with the licences it evaluates: at most one for each known connection. -/
def resolvedC : Bool × ℕ :=
  let r := mapCount (fun e => if (R.isHolder e.1 && R.isHolder e.2 && !decide (e.1 ∈ R.unsettled) &&
    !decide (e.2 ∈ R.unsettled)) then (R.lic (some e.1) (some e.2), 1) else (false, 0)) R.known
  (r.1.all id && R.refs.all fun x => decide (x ∈ R.unsettled) || R.settledBelow x, r.2)

/-- What the split procedure needs from licences: the sealing table, the two pieces of the top, and the outcomes of the
two checks. -/
structure Prepared where
  table : List (ℕ × Side)
  inTop : List Edge
  outTop : List Edge
  known : Bool
  resolved : Bool

/-- The preparation, with the licences it evaluates. -/
def prepare : Prepared × ℕ :=
  let t := σ.sealTC R
  let i := topInOf R t.1
  let k := knownC R
  let r := resolvedC R
  (⟨t.1, i.1, topOutOf R t.1, k.1, r.1⟩,
    t.2 + i.2 + (outerOf R t.1).length * (outerOf R t.1).length + k.2 + r.2)

namespace Prepared
variable (A : Prepared)

/-- The sealed side of a leaf of the bottom, read off the table. -/
def side (a : ℕ) : Side := ((R.bot.owner a).bind (A.table.lookup ·)).getD .out

/-- A connection of the bottom touching a leaf sealed inside. -/
def inside (e : Edge) : Bool := decide (A.side R e.1 = .ins) || decide (A.side R e.2 = .ins)

/-- The interface summaries of the outside pieces of the top and of the bottom, with the comparisons made. -/
def summaries (ℓ : ℕ) : (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ :=
  let t := summC A.outTop (faceOf A.table) ℓ
  let b := summC (R.bot.E.filter (!A.inside R ·)) (R.bot.leaves.filter fun a => decide (A.side R a = .face)).dedup ℓ
  ((t.1, b.1), t.2 + b.2)

/-- The split procedure from a preparation and two outside summaries, with the comparisons its searches make.  It
evaluates no licence. -/
def ask (tOut bOut : List (ℕ × ℕ × ℕ)) (S T : List ℕ) (ℓ : ℕ) : Out × ℕ :=
  if !R.wellDeclared then (.unsupported msgMalformed, 0)
  else if !(S ++ T).all (fun x => decide (x ∈ R.refs)) then (.unsupported msgUndeclared, 0)
  else if !settledB R S T then (.unsupported msgUnsettled, 0)
  else if !(σ.innerB R S && σ.innerB R T) then (.unsupported msgOuter, 0)
  else if !(R.presOK && A.known) then (.noAdmissible, 0)
  else
    let y := searchC (unitE A.inTop ++ tOut) (R.topSet S) (R.topSet T) ℓ
    if !y.1 then (.determined false, y.2)
    else if !A.resolved then (.unsupported msgUnresolved, y.2)
    else
      let z := searchC (unitE (R.bot.E.filter (A.inside R)) ++ bOut) (R.botSet S) (R.botSet T) ℓ
      (if z.1 then .determined true else .underdetermined, y.2 + z.2)

end Prepared

/-- One question put to a new preparation: the outcome of the split procedure, with the licences evaluated and the
comparisons made in summarizing and searching. -/
def run (S T : List ℕ) (ℓ : ℕ) : Out × ℕ :=
  let A := prepare σ R
  let s := A.1.summaries R ℓ
  let r := A.1.ask σ R s.1.1 s.1.2 S T ℓ
  (r.1, A.2 + s.2 + r.2)

theorem knownC_fst : (knownC R).1 = R.knownOK := by
  rw [Bool.eq_iff_iff]
  simp only [knownC, mapCount_fst, anyCount_fst, knownOK, holdersBelow, List.all_map, List.all_eq_true,
    Function.comp_apply, id, List.any_eq_true, List.mem_product, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists]
  exact forall₂_congr fun e _ => ⟨fun ⟨a, b, h, l⟩ => ⟨a, h.1.1, b, h.2.1, ⟨h.1.2, h.2.2⟩, l⟩,
    fun ⟨a, h, b, h', c, l⟩ => ⟨a, b, ⟨⟨h, c.1⟩, h', c.2⟩, l⟩⟩

theorem resolvedC_fst : (resolvedC R).1 = R.resolved := by
  simp only [resolvedC, mapCount_fst, List.all_map, Pres.resolved, settledBelow]
  congr 2; funext e
  simp only [Function.comp_apply, id]
  split <;> simp_all

theorem side_eq (hr : R.resolved = true) {a : ℕ} (ha : a ∈ R.bot.leaves) :
    (prepare σ R).1.side R a = σ.lside R R.bot a := by
  have look : ∀ (l : List ℕ) (o : ℕ), o ∈ l → (l.map fun h => (h, σ.sside R h)).lookup o = some (σ.sside R o) := by
    intro l o ho
    induction l with
    | nil => simp at ho
    | cons b l ih =>
      by_cases h : o = b
      · simp [h]
      · simpa [List.lookup, h, beq_eq_false_iff_ne.2 h] using ih (List.mem_of_ne_of_mem h ho)
  have ht : (prepare σ R).1.table = _ := σ.sealT_eq R
  cases ho : R.bot.owner a with
  | none => simp [Prepared.side, lside, ho]
  | some o =>
    have := R.mem_holders.2 ((R.bot_completes hr).own a ha o ho).1
    simp [Prepared.side, lside, ho, ht, look _ o (List.mem_dedup.2 this)]

theorem run_fst (S T : List ℕ) (ℓ : ℕ) : (run σ R S T ℓ).1 = σ.askLocal R S T ℓ := by
  have hk : (prepare σ R).1.known = R.knownOK := knownC_fst R
  have hr : (prepare σ R).1.resolved = R.resolved := resolvedC_fst R
  have hy : sRouteB (unitE (prepare σ R).1.inTop ++ summ (prepare σ R).1.outTop (faceOf (prepare σ R).1.table) ℓ)
    (R.topSet S) (R.topSet T) ℓ = σ.yesWith R (σ.topSumm R ℓ) S T ℓ := rfl
  have hb : R.resolved = true → sRouteB (unitE (R.bot.E.filter ((prepare σ R).1.inside R)) ++
      summ (R.bot.E.filter (!(prepare σ R).1.inside R ·))
      (R.bot.leaves.filter fun a => decide ((prepare σ R).1.side R a = .face)).dedup ℓ) (R.botSet S) (R.botSet T) ℓ =
      σ.botWith R (σ.botSumm R ℓ) S T ℓ := fun h => by
    have hl := (R.bot_completes h).edges
    have hi : ∀ e ∈ R.bot.E, (prepare σ R).1.inside R e = σ.touches R R.bot e := fun e he => by
      rw [Prepared.inside, side_eq σ R h (hl e he).1, side_eq σ R h (hl e he).2]; rfl
    rw [List.filter_congr hi, List.filter_congr fun e he => congrArg _ (hi e he),
      List.filter_congr (q := fun a => decide (σ.lside R R.bot a = .face)) fun a ha => by rw [side_eq σ R h ha]]
    rfl
  simp only [run, Prepared.ask, Prepared.summaries, askLocal, askWith, hk, hr, searchC_fst, summC_fst, hy,
    apply_ite Prod.fst]
  by_cases h : R.resolved = true
  · simp only [hb h]
  · simp [h]

theorem prepare_snd_le : (prepare σ R).2 ≤ (σ.insH R).length * (2 + 2 * (σ.outH R).length) +
    (σ.innerH R).length ^ 2 + (σ.outerL R).length ^ 2 +
    (R.known.map fun e => (R.holdersBelow e.1).length * (R.holdersBelow e.2).length).sum + R.known.length := by
  have hs := σ.sealTC_snd_le R
  have hi : (topInOf R (σ.sealTC R).1).2 ≤ (σ.innerH R).length ^ 2 := by
    have := topInOf_snd R (σ.sealTC R).1
    rw [show (innerOf (σ.sealTC R).1).length = _ from σ.innerOf_length R] at this
    nlinarith
  have hk : (knownC R).2 ≤ (R.known.map fun e => (R.holdersBelow e.1).length * (R.holdersBelow e.2).length).sum := by
    simp only [knownC]
    induction R.known with
    | nil => simp [mapCount]
    | cons e l ih =>
      have := anyCount_snd_le (fun q : ℕ × ℕ => R.lic (some q.1) (some q.2)) (R.holdersBelow e.1 ×ˢ R.holdersBelow e.2)
      rw [List.length_product] at this
      simpa [mapCount] using Nat.add_le_add this ih
  have hr : (resolvedC R).2 ≤ R.known.length := by
    refine (mapCount_snd_le _ (fun _ => true) 1 _ (fun e _ _ => ?_) (by simp)).trans (by simp)
    split <;> simp
  have ho : (outerOf R (σ.sealTC R).1).length * (outerOf R (σ.sealTC R).1).length = (σ.outerL R).length ^ 2 :=
    (sq _).symm
  simp only [prepare]
  omega

theorem run_snd_le (S T : List ℕ) (ℓ : ℕ) :
    (run σ R S T ℓ).2 ≤ 81 * ((ℓ + 1) ^ 3 * (R.holders.length + R.known.length + 1) ^ 5) := by
  obtain ⟨N, hN⟩ : ∃ N, N = R.holders.length + R.known.length + 1 := ⟨_, rfl⟩
  rw [← hN]
  have hd : R.holders.dedup.length ≤ R.holders.length := (List.dedup_sublist _).length_le
  have ht : (σ.sealTC R).1.length = R.holders.dedup.length := by
    rw [show (σ.sealTC R).1 = _ from σ.sealT_eq R, List.length_map]
  have hi : (innerOf (σ.sealTC R).1).length ≤ N := (List.length_filter_le _ _).trans (by omega)
  have ho : (outerOf R (σ.sealTC R).1).length ≤ N := by
    have := List.length_filter_le (fun p : ℕ × Side => decide (p.2 ≠ .ins)) (σ.sealTC R).1
    simp only [outerOf, List.length_append, List.length_map, List.length_singleton]; omega
  have hf : (faceOf (σ.sealTC R).1).length ≤ N := by
    have := List.length_filter_le (fun p : ℕ × Side => decide (p.2 = .face)) (σ.sealTC R).1
    simp only [faceOf, List.length_map]; omega
  have hb : R.bot.leaves.length ≤ 2 * N := by
    have := List.length_filter_le (fun h => !decide (h ∈ R.unsettled)) R.holders
    simp only [bot, botLeaves, coreHolders, List.length_append, List.length_flatMap, List.length_map,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    omega
  have hE : R.bot.E.length ≤ N := by simp [bot, botE]; omega
  have pairs (L : List ℕ) : (L.flatMap fun a => L.map fun c => (a, c)).length = L.length * L.length := by
    simp [List.length_flatMap]
  -- the preparation
  have h₁ : (prepare σ R).2 ≤ 6 * N ^ 3 := by
    have h := prepare_snd_le σ R
    have a : (σ.insH R).length ≤ N := (List.length_filter_le _ _).trans (by omega)
    have b : (σ.outH R).length + 1 ≤ N := by
      have : (σ.outH R).length ≤ _ := List.length_filter_le _ _
      omega
    have c : (R.known.map fun e => (R.holdersBelow e.1).length * (R.holdersBelow e.2).length).sum ≤ N * N ^ 2 := by
      refine (List.sum_le_card_nsmul _ (N ^ 2) ?_).trans
        (by rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega))
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro e _
      rw [sq]
      exact Nat.mul_le_mul ((List.length_filter_le _ _).trans (by omega)) ((List.length_filter_le _ _).trans (by omega))
    have d : (σ.innerH R).length ≤ N := by rw [← σ.innerOf_length R]; exact hi
    have e : (σ.outerL R).length ≤ N := ho
    have f := Nat.mul_le_mul a (show 2 + 2 * (σ.outH R).length ≤ 2 * N by omega)
    have g := Nat.pow_le_pow_left d 2
    have g' := Nat.pow_le_pow_left e 2
    have n1 : 1 ≤ N := by omega
    have n2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right n1 (by norm_num)
    have n3 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
    have k : R.known.length ≤ N := by omega
    nlinarith
  -- the pieces
  have eI : (prepare σ R).1.inTop.length ≤ N ^ 2 := by
    simp only [prepare, topInOf, List.length_map, filterCount_fst]
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    exact (Nat.mul_le_mul hi hi).trans (sq N).ge
  have eO : (prepare σ R).1.outTop.length ≤ N ^ 2 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [pairs]
    exact (Nat.mul_le_mul ho ho).trans (sq N).ge
  have eF : (R.bot.leaves.filter fun a => decide ((prepare σ R).1.side R a = .face)).dedup.length ≤ 2 * N :=
    ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans hb
  have eB (q : Edge → Bool) : (R.bot.E.filter q).length ≤ N := (List.length_filter_le _ _).trans hE
  have hT (X : List ℕ) : (R.topSet X).length ≤ N := (List.length_filter_le _ _).trans (by omega)
  have hB (X : List ℕ) : (R.botSet X).length ≤ 2 * N := (List.length_filter_le _ _).trans hb
  obtain ⟨l, hl⟩ : ∃ l, l = ℓ + 1 := ⟨_, rfl⟩
  rw [← hl]
  have l1 : 1 ≤ l := by omega
  have n1 : 1 ≤ N := by omega
  -- the summaries
  have h₂ : ((prepare σ R).1.summaries R ℓ).2 ≤ 16 * (l * N ^ 5) := by
    have u (E : List Edge) (I : List ℕ) (i e : ℕ) (hI : I.length ≤ i) (hE : E.length ≤ e) :
        (summC E I ℓ).2 ≤ 2 * l * (i * e * (i + e)) := (summC_snd_le E I ℓ).trans (by rw [← hl]; gcongr)
    have a := u _ (faceOf (prepare σ R).1.table) N (N ^ 2) hf eO
    have b := u _ _ (2 * N) N eF (eB (!(prepare σ R).1.inside R ·))
    have a' : 2 * l * (N * N ^ 2 * (N + N ^ 2)) = 2 * (l * N ^ 4) + 2 * (l * N ^ 5) := by ring
    have b' : 2 * l * (2 * N * N * (2 * N + N)) = 12 * (l * N ^ 3) := by ring
    have p1 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
    have p2 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
    have p3 := Nat.mul_le_mul_left l p1
    have p4 := Nat.mul_le_mul_left l p2
    simp only [Prepared.summaries]
    omega
  -- the searches
  have s₁ (L : List (ℕ × ℕ × ℕ)) (X Y : List ℕ) (c : ℕ) (hL : L.length ≤ c * (l * N ^ 2)) (hX : X.length ≤ 2 * N)
      (hY : Y.length ≤ 2 * N) : (searchC L X Y ℓ).2 ≤ c * (5 + 2 * c) * (l ^ 3 * N ^ 4) := by
    have e₁ : N ≤ l * N ^ 2 := (Nat.le_self_pow two_ne_zero N).trans (Nat.le_mul_of_pos_left _ l1)
    have e₂ : l ≤ l * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    calc _ ≤ _ := searchC_snd_le L X Y ℓ
      _ ≤ l * (c * (l * N ^ 2) * ((5 + 2 * c) * (l * N ^ 2))) := by
        gcongr
        · omega
        · nlinarith
      _ = _ := by ring
  have h₃ : ((prepare σ R).1.ask σ R ((prepare σ R).1.summaries R ℓ).1.1 ((prepare σ R).1.summaries R ℓ).1.2 S T ℓ).2 ≤
      59 * (l ^ 3 * N ^ 4) := by
    have w (E : List Edge) (I : List ℕ) (i : ℕ) (hI : I.length ≤ i) : (summ E I ℓ).length ≤ i * (ℓ * i) :=
      (summ_length_le E I ℓ).trans (by gcongr)
    have e₁ : 1 * (l * N ^ 2) = N ^ 2 + N * (ℓ * N) := by rw [hl]; ring
    have e₂ : 4 * (l * N ^ 2) = 4 * N ^ 2 + 2 * N * (ℓ * (2 * N)) := by rw [hl]; ring
    have e₃ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    have a := s₁ (unitE (prepare σ R).1.inTop ++ ((prepare σ R).1.summaries R ℓ).1.1) (R.topSet S) (R.topSet T) 1 (by
      have := w (prepare σ R).1.outTop (faceOf (prepare σ R).1.table) N hf
      simp only [Prepared.summaries, summC_fst, List.length_append, unitE, List.length_map]
      omega) ((hT S).trans (by omega)) ((hT T).trans (by omega))
    have b := s₁ (unitE (R.bot.E.filter ((prepare σ R).1.inside R)) ++ ((prepare σ R).1.summaries R ℓ).1.2) (R.botSet S)
      (R.botSet T) 4 (by
      have := w (R.bot.E.filter (!(prepare σ R).1.inside R ·)) _ (2 * N) eF
      have := eB ((prepare σ R).1.inside R)
      simp only [Prepared.summaries, summC_fst, List.length_append, unitE, List.length_map]
      omega) (hB S) (hB T)
    simp only [Prepared.ask]
    repeat' split
    all_goals (simp only; omega)
  have p1 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
  have p2 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right n1 (by norm_num)
  have p3 : l ≤ l ^ 3 := Nat.le_self_pow (by norm_num) l
  have p4 := Nat.mul_le_mul_left (l ^ 3) p2
  have p5 := Nat.mul_le_mul_right (N ^ 5) p3
  have p6 : N ^ 5 ≤ l ^ 3 * N ^ 5 := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [run]
  omega

/-! ## Reuse for another presentation -/

/-- The licences of `outsideAgreeB`, counted: a search for a pair of outer owners of `R` on which `R'` licenses
otherwise than `R`, whose own licences are taken as stored. -/
def recheck (R' : Pres) : Bool × ℕ :=
  anyCount (fun q : Option ℕ × Option ℕ => R'.lic q.1 q.2 != R.lic q.1 q.2) (σ.outerOwners R ×ˢ σ.outerOwners R)

theorem rebuild_le_recheck {R' : Pres} (h : σ.outsideAgreeB R R' = true) :
    (σ.topOutC R').2 ≤ (σ.sealTC R').2 + (recheck σ R R').2 := by
  simp only [outsideAgreeB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have all : ∀ (f : Option ℕ × Option ℕ → Bool) l, (∀ x ∈ l, f x = false) → (anyCount f l).2 = l.length := by
    intro f l hl
    induction l with
    | nil => rfl
    | cons x l ih => simp [anyCount, hl x (by simp), ih fun y hy => hl y (by simp [hy])]
  have hr : (recheck σ R R').2 = (σ.outerOwners R).length * (σ.outerOwners R).length := by
    rw [recheck, all _ _ fun q hq => ?_, List.length_product]
    simpa using h.2 q.1 (List.mem_product.1 hq).1 q.2 (List.mem_product.1 hq).2
  have hl : (σ.outerL R').length ≤ (σ.outerOwners R).length := by
    have e : σ.outerL R' = R'.holders.dedup.filter (fun x => decide (σ.sside R' x ≠ .ins)) ++ [R'.hub] := by
      simp only [outerL, outerOf, σ.sealT_eq R', List.filter_map, List.map_map]
      exact congrArg (· ++ _) (List.map_id _)
    simp only [e, outerOwners, List.length_append, List.length_cons, List.length_map, List.length_nil]
    refine Nat.add_le_add_right (((List.nodup_dedup _).filter _).subperm fun x hx => ?_).length_le _
    simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq] at hx ⊢
    obtain ⟨a, b⟩ := (h.1.1 x hx.1).resolve_left hx.2
    exact ⟨a, b ▸ hx.2⟩
  have hp : (σ.topOutC R').2 = (σ.sealTC R').2 + (σ.outerL R').length * (σ.outerL R').length := by
    show _ + (List.length _) = _
    simp [List.length_flatMap, outerL, sealT]
  rw [hp, hr]
  exact Nat.add_le_add_left (Nat.mul_le_mul hl hl) _

theorem ask_reuse {R' : Pres} (h : σ.outsideAgreeB R R' = true) (b : List (ℕ × ℕ × ℕ)) (S T : List ℕ) (ℓ : ℕ) :
    (prepare σ R').1.ask σ R' ((prepare σ R).1.summaries R ℓ).1.1 b S T ℓ =
      (prepare σ R').1.ask σ R' ((prepare σ R').1.summaries R' ℓ).1.1 b S T ℓ := by
  have nd (P : Pres) : (faceOf (prepare σ P).1.table).Nodup := by
    have : (prepare σ P).1.table = _ := σ.sealT_eq P
    simp only [this, faceOf, List.filter_map, List.map_map]
    exact ((List.nodup_dedup _).filter _).map fun _ _ h => h
  have hp : (((prepare σ R).1.summaries R ℓ).1.1).Perm ((prepare σ R').1.summaries R' ℓ).1.1 := by
    simp only [Prepared.summaries, summC_fst]
    exact (List.perm_ext_iff_of_nodup (nodup_summ _ _ (nd R) ℓ) (nodup_summ _ _ (nd R') ℓ)).2 fun x =>
      (σ.topSumm_agree R h ℓ x).symm
  simp only [Prepared.ask, searchC_perm _ _ (hp.append_left _)]

theorem sum_run (Q : List (List ℕ × List ℕ)) (ℓ : ℕ) :
    let A := prepare σ R
    let s := A.1.summaries R ℓ
    (Q.map fun q => (run σ R q.1 q.2 ℓ).2).sum =
      Q.length * (A.2 + s.2) + (Q.map fun q => (A.1.ask σ R s.1.1 s.1.2 q.1 q.2 ℓ).2).sum := by
  simp [run, List.sum_map_add, Nat.mul_add]

/-! ## Licences evaluated and none kept -/

namespace Unlicensed

/-- Two closed points under a whole that excludes every connection inside it. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [2, 3], [], [], [], [(1, 1)]⟩

theorem counts : (topIn ⟨[2, 3], []⟩ P).length = 0 ∧ (sealTC ⟨[2, 3], []⟩ P).2 = 4 ∧
    (topInC ⟨[2, 3], []⟩ P).2 = 4 + 2 ^ 2 := by decide

end Unlicensed

end Cascade.Form.OpenGlue.SplitCosts
