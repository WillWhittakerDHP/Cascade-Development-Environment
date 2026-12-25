import CascadeMemory.ChoiceSystem.Predecessor.Computable
import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# Computable finite bases: decidable horizons, certified losses

With a computable finite basis of enabled choices and listed finite response sets, every horizon is
decidable, uniformly in the system, the start and the horizon, and non-viability is recursively
enumerable: the horizon at which a start is lost certifies it.  Every recursively enumerable set reduces
to non-viability in such a family, one in which the whole space is an invariant as soon as some state is viable
(`exists_computableBasis_not_mem_V`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

theorem computablePred_forall_mem {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) {q : α × β → Prop} (hq : ComputablePred q) :
    ComputablePred fun a => ∀ b ∈ f a, q (a, b) := by
  classical
  have hstep : Computable₂ fun (a : α) (p : ℕ × Bool) =>
      p.2 && (Option.casesOn ((f a)[p.1]?) true fun b => decide (q (a, b)) : Bool) :=
    Primrec.and.to_comp.comp (Computable.snd.comp .snd) (Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp .fst) (Computable.fst.comp .snd)) (.const true)
      (hq.decide.comp ((Computable.fst.comp .fst).pair .snd)))
  refine Computable.computablePred ((Computable.nat_rec (Computable.list_length.comp hf)
    (.const true) hstep).of_eq fun a => ?_)
  have key : ∀ n, (Nat.rec true (fun k r => r && (Option.casesOn ((f a)[k]?) true
      fun b => decide (q (a, b)) : Bool)) n : Bool) = true ↔ ∀ k < n, ∀ b, (f a)[k]? = some b → q (a, b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Bool.and_eq_true, ih, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
      cases (f a)[n]? <;> simp
  rw [Bool.eq_iff_iff, key, decide_eq_true_iff]
  constructor
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    exact h k hk _ (List.getElem?_eq_getElem hk)
  · exact fun h k _ b hb => h b (List.mem_of_getElem? hb)

/-- A computable finite basis for a family of systems: at each state a list of enabled choices serving
for all of them, each with the list of its responses. -/
structure ComputableBasis (M : ℕ → ChoiceSys ℕ ℕ) where
  menu : ℕ × ℕ → List ℕ
  res : (ℕ × ℕ) × ℕ → List ℕ
  adm : ComputablePred fun a : ℕ × ℕ => a.2 ∈ (M a.1).adm
  computable_menu : Computable menu
  computable_res : Computable res
  enabled : ∀ e s, ∀ b ∈ menu (e, s), (M e).en s b
  basis : ∀ e s c, (M e).en s c → ∃ b ∈ menu (e, s), (M e).resp s b ⊆ (M e).resp s c
  mem_res : ∀ e s, ∀ b ∈ menu (e, s), ∀ t, t ∈ res ((e, s), b) ↔ t ∈ (M e).resp s b

variable {M : ℕ → ChoiceSys ℕ ℕ}

theorem ComputableBasis.V_eq_L (B : ComputableBasis M) (e : ℕ) : V (M e) = L (M e) :=
  V_eq_L_of_finiteBasis _ fun s _ => ⟨(B.menu (e, s)).toFinset, by simpa using B.enabled e s,
    by simpa using B.basis e s⟩

theorem ComputableBasis.mem_iter_succ (B : ComputableBasis M) (e s n : ℕ) :
    s ∈ iter (M e) (n + 1) ↔ s ∈ (M e).adm ∧
      ∃ c ∈ B.menu (e, s), ∀ t ∈ B.res ((e, s), c), t ∈ iter (M e) n := by
  refine and_congr_right fun _ => ⟨fun ⟨c, hc, hr⟩ => ?_, fun ⟨c, hc, hr⟩ =>
    ⟨c, B.enabled _ _ _ hc, fun t ht => hr t ((B.mem_res _ _ _ hc t).2 ht)⟩⟩
  obtain ⟨b, hb, h⟩ := B.basis _ _ _ hc
  exact ⟨b, hb, fun t ht => hr (h ((B.mem_res _ _ _ hb t).1 ht))⟩

theorem _root_.ComputablePred.comp {α β : Type} [Primcodable α] [Primcodable β] {q : β → Prop}
    (hq : ComputablePred q) {f : α → β} (hf : Computable f) : ComputablePred fun a => q (f a) := by
  classical exact Computable.computablePred (hq.decide.comp hf)

theorem _root_.ComputablePred.and {α : Type} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  refine Computable.computablePred ?_
  simpa using Primrec.and.to_comp.comp hp.decide hq.decide

theorem ComputableBasis.computablePred_mem_iter (B : ComputableBasis M) :
    ComputablePred fun a : (ℕ × ℕ) × ℕ => a.1.2 ∈ iter (M a.1.1) a.2 := by
  classical
  -- a finite table of verdicts `((state, horizon), verdict)`, each justified by the others
  let D : ℕ → List ((ℕ × ℕ) × Bool) := fun w =>
    (Encodable.decode w).getD []
  let Ok : ℕ → List ((ℕ × ℕ) × Bool) → (ℕ × ℕ) × Bool → Prop := fun e W x =>
    (x.2 = true ↔ x.1.1 ∈ (M e).adm ∧ ¬ (x.1.2 ≠ 0 ∧ ∀ c ∈ B.menu (e, x.1.1),
      ¬ ∀ u ∈ B.res ((e, x.1.1), c), (((u, x.1.2 - 1), x.2) ∈ W ↔ x.2 = true)))
  let Q : ℕ × (ℕ × ℕ) × Bool → ℕ → Prop := fun a w => a.2 ∈ D w ∧ ∀ x ∈ D w, Ok a.1 (D w) x
  have hQ : ComputablePred fun a : (ℕ × (ℕ × ℕ) × Bool) × ℕ => Q a.1 a.2 := by
    have hD : Primrec D := Primrec.option_getD.comp .decode (.const [])
    have hm : ComputablePred fun a : ((ℕ × ℕ) × Bool) × List ((ℕ × ℕ) × Bool) => a.1 ∈ a.2 :=
      (Primrec.nat_lt.comp (Primrec.list_idxOf.comp .fst .snd)
        (Primrec.list_length.comp .snd)).computablePred.of_eq fun a => List.idxOf_lt_length_iff
    have hb : ComputablePred fun b : Bool => b = true :=
      (Primrec.eq.comp .id (.const true)).computablePred
    have iff' : ∀ {α : Type} [Primcodable α] {p q : α → Prop}, ComputablePred p → ComputablePred q →
        ComputablePred fun a => p a ↔ q a := fun hp hq =>
      ((hp.and hq.not).not.and (hq.and hp.not).not).of_eq fun _ => by tauto
    refine (hm.comp (Computable.pair (.comp .snd .fst) (.comp hD.to_comp .snd))).and ?_
    refine computablePred_forall_mem (hD.to_comp.comp .snd)
      (q := fun x : ((ℕ × (ℕ × ℕ) × Bool) × ℕ) × (ℕ × ℕ) × Bool => Ok x.1.1.1 (D x.1.2) x.2) ?_
    have hs : Primrec fun x : ((ℕ × (ℕ × ℕ) × Bool) × ℕ) × (ℕ × ℕ) × Bool => (x.1.1.1, x.2.1.1) :=
      (Primrec.fst.comp (Primrec.fst.comp .fst)).pair (Primrec.fst.comp (Primrec.fst.comp .snd))
    refine iff' (hb.comp (.comp .snd .snd)) ((B.adm.comp hs.to_comp).and (.not (.and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) (.const 0)).computablePred.not ?_)))
    refine computablePred_forall_mem (B.computable_menu.comp hs.to_comp)
      (q := fun x : (((ℕ × (ℕ × ℕ) × Bool) × ℕ) × (ℕ × ℕ) × Bool) × ℕ =>
        ¬ ∀ u ∈ B.res ((x.1.1.1.1, x.1.2.1.1), x.2),
          (((u, x.1.2.1.2 - 1), x.1.2.2) ∈ D x.1.1.2 ↔ x.1.2.2 = true)) ?_
    refine (computablePred_forall_mem
      (B.computable_res.comp ((hs.comp .fst).pair .snd).to_comp)
      (q := fun x : ((((ℕ × (ℕ × ℕ) × Bool) × ℕ) × (ℕ × ℕ) × Bool) × ℕ) × ℕ =>
        (((x.2, x.1.1.2.1.2 - 1), x.1.1.2.2) ∈ D x.1.1.1.2 ↔ x.1.1.2.2 = true)) ?_).not
    have h2 : Primrec fun x : ((((ℕ × (ℕ × ℕ) × Bool) × ℕ) × (ℕ × ℕ) × Bool) × ℕ) × ℕ => x.1.1 :=
      Primrec.fst.comp .fst
    have hv := Primrec.snd.comp (Primrec.snd.comp h2)
    exact iff' (hm.comp (((Primrec.snd.pair (Primrec.pred.comp (Primrec.snd.comp (Primrec.fst.comp
      (Primrec.snd.comp h2))))).pair hv).pair (hD.comp (Primrec.snd.comp (Primrec.fst.comp h2)))).to_comp)
      (hb.comp hv.to_comp)
  have hOk : ∀ e W s k b, Ok e W ((s, k + 1), b) ↔ (b = true ↔ s ∈ (M e).adm ∧
      ∃ c ∈ B.menu (e, s), ∀ u ∈ B.res ((e, s), c), (((u, k), b) ∈ W ↔ b = true)) := fun e W s k b => by
    simp only [Ok, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and, Nat.add_sub_cancel]
    push Not
    rfl
  have key : ∀ e x, (x.2 = true ↔ x.1.1 ∈ iter (M e) x.1.2) ↔ ∃ w, Q (e, x) w := by
    intro e x
    constructor
    · have ex : ∀ n s, ∃ W : List ((ℕ × ℕ) × Bool), ((s, n), decide (s ∈ iter (M e) n)) ∈ W ∧
          ∀ x ∈ W, x.2 = decide (x.1.1 ∈ iter (M e) x.1.2) ∧ ∀ k, x.1.2 = k + 1 →
            ∀ c ∈ B.menu (e, x.1.1), ∀ u ∈ B.res ((e, x.1.1), c),
              ((u, k), decide (u ∈ iter (M e) k)) ∈ W := by
        intro n
        induction n with
        | zero => exact fun s => ⟨[((s, 0), decide (s ∈ iter (M e) 0))], by simp, by simp⟩
        | succ n ih =>
          intro s
          choose W hW h using ih
          refine ⟨((s, n + 1), decide (s ∈ iter (M e) (n + 1))) ::
            (B.menu (e, s)).flatMap fun c => (B.res ((e, s), c)).flatMap W, by simp, fun x hx => ?_⟩
          obtain rfl | hx := List.mem_cons.1 hx
          · refine ⟨rfl, ?_⟩
            rintro _ ⟨⟩ c hc u hu
            exact .tail _ (List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨u, hu, hW u⟩⟩)
          · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
            obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
            exact ⟨(h t x hx).1, fun k hk c' hc' u hu => .tail _ (List.mem_flatMap.2
              ⟨c, hc, List.mem_flatMap.2 ⟨t, ht, (h t x hx).2 k hk c' hc' u hu⟩⟩)⟩
      intro hx
      obtain ⟨W, hW, h⟩ := ex x.1.2 x.1.1
      have hx' : x = (x.1, decide (x.1.1 ∈ iter (M e) x.1.2)) :=
        Prod.ext rfl (by rw [Bool.eq_iff_iff, hx, decide_eq_true_iff])
      refine ⟨Encodable.encode W, ?_⟩
      simp only [Q, D, Encodable.encodek, Option.getD_some]
      refine ⟨hx' ▸ hW, ?_⟩
      rintro ⟨⟨s, k⟩, b⟩ hy
      obtain ⟨hb, hc⟩ := h _ hy
      dsimp only at hb hc
      obtain _ | k := k
      · simpa [Ok, iter] using (Bool.eq_iff_iff.1 hb).trans decide_eq_true_iff
      · have hu : ∀ c ∈ B.menu (e, s), ∀ u ∈ B.res ((e, s), c),
            ((((u, k), b) ∈ W ↔ b = true) ↔ u ∈ iter (M e) k) := fun c hc' u hu => by
          have h1 := hc k rfl c hc' u hu
          have h2 := fun hm => (h ((u, k), b) hm).1
          cases b
          · simp only [Bool.false_eq_true, iff_false]
            exact ⟨fun hm => by_contra fun hk => hm (by simpa [hk] using h1),
              fun hk hm => by simpa [hk] using h2 hm⟩
          · simp only [iff_true]
            exact ⟨fun hm => by simpa using h2 hm, fun hk => by simpa [hk] using h1⟩
        have : s ∈ iter (M e) (k + 1) ↔ s ∈ (M e).adm ∧ ∃ c ∈ B.menu (e, s), ∀ u ∈ B.res ((e, s), c),
            (((u, k), b) ∈ W ↔ b = true) := (B.mem_iter_succ e s k).trans <| and_congr_right fun _ =>
          exists_congr fun c => and_congr_right fun hc => forall₂_congr fun u hu' => (hu c hc u hu').symm
        exact (hOk ..).2 (((Bool.eq_iff_iff.1 hb).trans decide_eq_true_iff).trans this)
    · rintro ⟨w, hx, h⟩
      have : ∀ k, ∀ x ∈ D w, x.1.2 = k → (x.2 = true ↔ x.1.1 ∈ iter (M e) k) := by
        intro k
        induction k with
        | zero =>
          intro x hx hk
          simpa [Ok, hk, iter] using h x hx
        | succ k ih =>
          rintro ⟨⟨s, _⟩, b⟩ hx rfl
          have hs := (hOk ..).1 (h _ hx)
          have ih' : ∀ u, ((u, k), b) ∈ D w → (b = true ↔ u ∈ iter (M e) k) := fun u hu => ih _ hu rfl
          simp only [B.mem_iter_succ]
          cases b
          · simp only [Bool.false_eq_true, iff_false, false_iff] at hs ih' ⊢
            exact fun ⟨ha, c, hc, hr⟩ => hs ⟨ha, c, hc, fun u hu hm => ih' u hm (hr u hu)⟩
          · simp only [iff_true, true_iff] at hs ih' ⊢
            exact ⟨hs.1, hs.2.imp fun c hc => ⟨hc.1, fun u hu => ih' u (hc.2 u hu)⟩⟩
      exact this _ x hx rfl
  rw [ComputablePred.computable_iff_re_compl_re']
  have hQ' : ∀ b, ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => Q (a.1.1.1, (a.1.1.2, a.1.2), b) a.2 :=
    fun b => ComputablePred.comp (q := fun a : (ℕ × (ℕ × ℕ) × Bool) × ℕ => Q a.1 a.2) hQ
      (((Primrec.fst.comp (Primrec.fst.comp .fst)).pair (((Primrec.snd.comp
        (Primrec.fst.comp .fst)).pair (Primrec.snd.comp .fst)).pair (.const b))).pair .snd).to_comp
  exact ⟨rePred_iff_exists_computablePred.2 ⟨fun a => Q (a.1.1, (a.1.2, a.2), true),
    hQ' true, fun a => by simp [← key]⟩,
    rePred_iff_exists_computablePred.2 ⟨fun a => Q (a.1.1, (a.1.2, a.2), false),
    hQ' false, fun a => by simp [← key]⟩⟩

theorem ComputableBasis.rePred_not_mem_V (B : ComputableBasis M) :
    REPred fun a : ℕ × ℕ => a.2 ∉ V (M a.1) :=
  rePred_iff_exists_computablePred.2 ⟨fun a n => a.2 ∉ iter (M a.1) n,
    B.computablePred_mem_iter.not, fun a => by simp [B.V_eq_L, L]⟩

theorem exists_computableBasis_not_mem_V {p : ℕ → Prop} (hp : REPred p) :
    ∃ M, Nonempty (ComputableBasis M) ∧ (∀ x, p x ↔ 0 ∉ V (M x)) ∧
      ∀ x, (V (M x)).Nonempty → Set.univ ⊆ P (M x) Set.univ := by
  obtain ⟨Q, hQ, h⟩ := rePred_iff_exists_computablePred.1 hp
  let M : ℕ → ChoiceSys ℕ ℕ := fun x =>
    ⟨{k | ∀ j ∈ List.range (k + 1), ¬ Q x j}, fun _ c => c = 0, fun k _ => {k + 1}⟩
  have hinv : ∀ x, (V (M x)).Nonempty → ∀ j, ¬ Q x j := by
    rintro x ⟨s, hs⟩ j
    have hk : ∀ k, s + k ∈ V (M x) := fun k => by
      induction k with
      | zero => exact hs
      | succ k ih => obtain ⟨-, _, -, hr⟩ := (P _).map_gfp.ge ih; exact hr rfl
    exact V_sub_adm _ (hk j) j (List.mem_range.2 (by omega))
  have huniv : ∀ x, (∀ j, ¬ Q x j) → Set.univ ⊆ P (M x) Set.univ :=
    fun x hx k _ => ⟨fun j _ => hx j, 0, rfl, Set.subset_univ _⟩
  refine ⟨M, ⟨⟨fun _ => [0], fun a => [a.1.2 + 1], ?_, .const _, ?_, by simp [M], by simp [M], by simp [M]⟩⟩,
    fun x => ?_, fun x hx => huniv x (hinv x hx)⟩
  · refine computablePred_forall_mem (f := fun a : ℕ × ℕ => List.range (a.2 + 1))
      (q := fun a : (ℕ × ℕ) × ℕ => ¬ Q a.1.1 a.2)
      (Primrec.list_range.comp (Primrec.succ.comp .snd)).to_comp ?_
    exact ComputablePred.comp (q := fun a : ℕ × ℕ => ¬ Q a.1 a.2) hQ.not
      ((Computable.fst.comp .fst).pair .snd)
  · exact (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) (.const [])).to_comp
  · rw [h, ← not_iff_not, not_exists, not_not]
    exact ⟨fun hx => (P _).le_gfp (huniv x hx) trivial, fun h0 => hinv x ⟨0, h0⟩⟩

end Cascade.ChoiceSystem.Predecessor
