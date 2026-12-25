import CascadeMemory.Form.LeafClaim.FlagExactness

/-!
# Quantified portion formulas compiled to kind flags

Let the declared containment of `P` be coherent (`struct`), let `χ` quantify over portions by local formulas that read
no connection, and let no holder below a quantified scope have a declared part.  Then one flag for each such holder and
each set of the features of `χ`, saying that some leaf of the holder has exactly those features, translates `χ`: the
compiled test is satisfiable exactly when `χ` holds in some completion with a leaf valuation (`sat_test_iff`).  Two
tests give the possible answers to a question under a premise, and the procedure refuses outside the guard
(`possibleAnswers`, `possibleAnswers_spec`).  Whole routes may occur in `χ`.  With `k` distinct features a holder gets
`2 ^ k` flags.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.PortionFormulas

/-- The features a local formula mentions. -/
def LF.feats : LF → List ℕ
  | feat a => [a]
  | not p => p.feats
  | and p q | or p q => p.feats ++ q.feats
  | _ => []

/-- The features a claim mentions. -/
def QF.feats : QF → List ℕ
  | exs _ ψ | alls _ ψ => ψ.feats
  | not p => p.feats
  | and p q | or p q => p.feats ++ q.feats
  | _ => []

/-- The scopes a claim quantifies over. -/
def QF.scopes : QF → List ℕ
  | exs x _ | alls x _ => [x]
  | not p => p.scopes
  | and p q | or p q => p.scopes ++ q.scopes
  | _ => []

end Cascade.Form.LeafClaim.PortionFormulas

namespace Cascade.Form.LeafClaim.PortionKinds
open _root_.Form _root_.Form.Pres PortionFormulas FlagTranslation

/-- The guard: no local formula reads a connection, and no holder below a quantified scope has a declared part. -/
def guard (P : Pres) (χ : QF) : Bool :=
  χ.edgeFree && χ.scopes.all fun x => (P.holdersBelow x).all fun h => !P.hasChild h

/-- A connection-free local formula at a leaf of the holder `h` whose features are those in `k`. -/
def evalK (P : Pres) (h : ℕ) (k : List ℕ) : LF → Bool
  | .tt => true
  | .ff | .inFrom _ => false
  | .feat a => decide (a ∈ k)
  | .under y => decide (y ∈ P.ups h)
  | .not p => !evalK P h k p
  | .and p q => evalK P h k p && evalK P h k q
  | .or p q => evalK P h k p || evalK P h k q

/-- "Some leaf of the holder `h` has, of the features considered, exactly those in `k`." -/
def flag (h : ℕ) (k : List ℕ) : Lf := .atom (.attr (Encodable.encode k) h)

/-- Some leaf below `x` has a kind satisfying `ψ`, or `¬ψ` if `b` is `false`. -/
def someKind (P : Pres) (fs : List ℕ) (x : ℕ) (ψ : LF) (b : Bool) : Lf :=
  Lf.disj ((P.holdersBelow x).flatMap fun h => (fs.sublists.filter fun k => evalK P h k ψ == b).map (flag h))

def compile (P : Pres) (fs : List ℕ) : QF → Lf
  | .tt => .tt
  | .ff => .ff
  | .route S T ℓ => .atom (.route S T ℓ)
  | .ex x => .atom (.ex x)
  | .exs x ψ => someKind P fs x ψ true
  | .alls x ψ => .not (someKind P fs x ψ false)
  | .not p => .not (compile P fs p)
  | .and p q => .and (compile P fs p) (compile P fs q)
  | .or p q => .or (compile P fs p) (compile P fs q)

/-- A holder in `hs` exists when and only when it has a flag, and a point has at most one. -/
def kindLaws (P : Pres) (fs hs : List ℕ) : Lf :=
  Lf.conj (hs.map fun h => .and (Lf.imp (.atom (.ex h)) (Lf.disj (fs.sublists.map (flag h))))
    (Lf.conj (fs.sublists.flatMap fun k => Lf.imp (flag h k) (.atom (.ex h)) ::
      (fs.sublists.filter fun k' => P.isPoint h && k != k').map fun k' => .not (.and (flag h k) (flag h k')))))

/-- The compiled test. -/
def test (P : Pres) (χ : QF) : Lf :=
  .and (compile P χ.feats.dedup χ) (kindLaws P χ.feats.dedup (χ.scopes.flatMap P.holdersBelow))

variable {P : Pres} {G H : Comp} {v : Val} {w : LVal} {fs : List ℕ}

theorem kindLaws_iff {hs : List ℕ} : (kindLaws P fs hs).holds P G v ↔ ∀ h ∈ hs,
    (P.Exists G h ↔ ∃ k ∈ fs.sublists, v.attr (Encodable.encode k) h = true) ∧
    (P.isPoint h = true → ∀ k ∈ fs.sublists, ∀ k' ∈ fs.sublists, v.attr (Encodable.encode k) h = true →
      v.attr (Encodable.encode k') h = true → k = k') := by
  simp only [kindLaws, Lf.holds_conj, List.forall_mem_map]
  refine forall₂_congr fun h _ => ?_
  simp only [Lf.holds, Lf.holds_imp, Lf.holds_conj, Lf.holds_disj, List.mem_map, exists_exists_and_eq_and,
    List.mem_flatMap, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne, flag, AHolds]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun ⟨k, hk, hv⟩ => Lf.holds_imp.1 (h2 _ ⟨k, hk, .inl rfl⟩) hv⟩, fun hp k hk k' hk' a b => ?_⟩
    by_contra hne
    exact h2 _ ⟨k, hk, .inr ⟨k', ⟨hk', hp, hne⟩, rfl⟩⟩ ⟨a, b⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, ?_⟩
    rintro _ ⟨k, hk, rfl | ⟨k', ⟨hk', hp, hne⟩, rfl⟩⟩
    · exact Lf.holds_imp.2 fun hv => h1.2 ⟨k, hk, hv⟩
    · exact fun ⟨a, b⟩ => hne (h2 hp k hk k' hk' a b)

/-- The considered features of a leaf. -/
def kind (fs : List ℕ) (w : LVal) (l : ℕ) : List ℕ := fs.filter fun a => w a l

theorem evalK_iff {h l : ℕ} (ho : G.owner l = some h) : ∀ ψ : LF, ψ.edgeFree = true → ψ.feats ⊆ fs →
    (evalK P h (kind fs w l) ψ = true ↔ ψ.holds P G w l)
  | .tt, _, _ | .ff, _, _ => by simp [evalK, LF.holds]
  | .feat a, _, hf => by simp [evalK, LF.holds, kind, hf (List.mem_singleton.2 rfl)]
  | .under y, _, _ => by simp [evalK, LF.holds, den, ho]
  | .inFrom _, he, _ => by simp [LF.edgeFree] at he
  | .not p, he, hf => by simp [evalK, LF.holds, ← evalK_iff ho p he hf]
  | .and p q, he, hf | .or p q, he, hf => by
    simp only [LF.edgeFree, Bool.and_eq_true] at he
    simp only [LF.feats, List.append_subset] at hf
    simp [evalK, LF.holds, ← evalK_iff ho p he.1 hf.1, ← evalK_iff ho q he.2 hf.2]

/-- `v` flags the kinds that occur among the leaves of `h` in `(H, w)`. -/
def Flags (fs : List ℕ) (v : Val) (H : Comp) (w : LVal) (h : ℕ) : Prop :=
  ∀ k ∈ fs.sublists, v.attr (Encodable.encode k) h = true ↔ ∃ l ∈ H.leaves, H.owner l = some h ∧ kind fs w l = k

theorem someKind_iff (hH : P.Completes H) {x : ℕ} (hv : ∀ h ∈ P.holdersBelow x, Flags fs v H w h) {ψ : LF}
    (he : ψ.edgeFree = true) (hf : ψ.feats ⊆ fs) (b : Bool) :
    (someKind P fs x ψ b).holds P G v ↔ ∃ l ∈ H.leaves, P.den H x l ∧ (ψ.holds P H w l ↔ b = true) := by
  have e : ∀ h l, H.owner l = some h → ((evalK P h (kind fs w l) ψ == b) = true ↔ (ψ.holds P H w l ↔ b = true)) :=
    fun h l ho => by rw [← evalK_iff ho ψ he hf, beq_iff_eq, Bool.eq_iff_iff]
  simp only [someKind, Lf.holds_disj, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨h, hh, k, ⟨hk, hb⟩, rfl⟩, ha⟩
    obtain ⟨l, hl, ho, rfl⟩ := (hv h hh k hk).1 ha
    exact ⟨l, hl, ⟨h, ho, (P.mem_holdersBelow.1 hh).2⟩, (e h l ho).1 hb⟩
  · rintro ⟨l, hl, ⟨h, ho, hx⟩, hb⟩
    have hh := P.mem_holdersBelow.2 ⟨(hH.own l hl h ho).1, hx⟩
    have hk : kind fs w l ∈ fs.sublists := List.mem_sublists.2 List.filter_sublist
    exact ⟨_, ⟨h, hh, _, ⟨hk, (e h l ho).2 hb⟩, rfl⟩, (hv h hh _ hk).2 ⟨l, hl, ho, rfl⟩⟩

theorem compile_iff (hH : P.Completes H) (hr : ∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ)
    (hx : ∀ x, P.Exists G x ↔ P.Exists H x) : ∀ χ : QF, χ.edgeFree = true → χ.feats ⊆ fs →
    (∀ x ∈ χ.scopes, ∀ h ∈ P.holdersBelow x, Flags fs v H w h) → ((compile P fs χ).holds P G v ↔ χ.holds P H w)
  | .tt, _, _, _ | .ff, _, _, _ => Iff.rfl
  | .route S T ℓ, _, _, _ => hr S T ℓ
  | .ex x, _, _, _ => hx x
  | .exs x ψ, he, hf, hv => by
    simpa [compile, QF.holds] using someKind_iff hH (hv x (List.mem_singleton.2 rfl)) he hf true
  | .alls x ψ, he, hf, hv => by
    simpa [compile, Lf.holds, QF.holds] using not_congr
      (someKind_iff (G := G) hH (hv x (List.mem_singleton.2 rfl)) he hf false)
  | .not p, he, hf, hv => not_congr (compile_iff hH hr hx p he hf hv)
  | .and p q, he, hf, hv | .or p q, he, hf, hv => by
    simp only [QF.edgeFree, Bool.and_eq_true] at he
    simp only [QF.feats, List.append_subset] at hf
    simp only [QF.scopes, List.mem_append] at hv
    simp only [compile, Lf.holds, QF.holds, compile_iff hH hr hx p he.1 hf.1 fun x h => hv x (.inl h),
      compile_iff hH hr hx q he.2 hf.2 fun x h => hv x (.inr h)]

theorem den_iff_owner (hs : P.struct = true) (hG : P.Completes G) {h l : ℕ} (hc : P.hasChild h = false)
    (hl : l ∈ G.leaves) : P.den G h l ↔ G.owner l = some h := by
  refine ⟨fun ⟨o, ho, hx⟩ => ?_, fun ho => ⟨h, ho, P.self_mem_ups h⟩⟩
  rcases (P.struct_up hs (P.mem_refs_of_isHolder (hG.own l hl o ho).1) hx).2.2 with e | ⟨c, -, e⟩
  · exact e ▸ ho
  · simp [P.hasChild_of_parentOf e] at hc

theorem sat_test_iff (hs : P.struct = true) {χ : QF} (hg : guard P χ = true) :
    P.sat (test P χ) = true ↔ ∃ G w, P.Completes G ∧ χ.holds P G w := by
  classical
  simp only [guard, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨he, hc⟩ := hg
  rw [P.sat_iff hs]
  simp only [test, Lf.holds, kindLaws_iff, List.mem_flatMap, forall_exists_index, and_imp]
  have hf0 : χ.feats ⊆ χ.feats.dedup := fun _ => List.mem_dedup.2
  have nd := List.nodup_dedup χ.feats
  generalize χ.feats.dedup = fs at hf0 nd ⊢
  have mk : ∀ w l, kind fs w l ∈ fs.sublists := fun w l => List.mem_sublists.2 List.filter_sublist
  constructor
  · rintro ⟨G, v, hG, hχ, hL⟩
    -- one flagged kind for the old leaves of each holder, and one new leaf for each flag at an open holder
    have hk : ∀ h, ∃ k, ∀ x ∈ χ.scopes, h ∈ P.holdersBelow x → P.Exists G h →
        k ∈ fs.sublists ∧ v.attr (Encodable.encode k) h = true := by
      intro h
      by_cases hh : ∃ x ∈ χ.scopes, h ∈ P.holdersBelow x ∧ P.Exists G h
      · obtain ⟨x, hx, hb, hE⟩ := hh
        obtain ⟨k, hk⟩ := (hL h x hx hb).1.1 hE
        exact ⟨k, fun _ _ _ _ => hk⟩
      · exact ⟨[], fun x hx hb hE => absurd ⟨x, hx, hb, hE⟩ hh⟩
    choose k hk using hk
    let N : List New := ((χ.scopes.flatMap P.holdersBelow).filter fun h => !P.isPoint h).flatMap fun h =>
      (fs.sublists.filter fun k => v.attr (Encodable.encode k) h).map fun k => (h, k, none)
    have mN : ∀ n, n ∈ N ↔ (∃ x ∈ χ.scopes, n.1 ∈ P.holdersBelow x) ∧ P.isPoint n.1 = false ∧
        n.2.1 ∈ fs.sublists ∧ v.attr (Encodable.encode n.2.1) n.1 = true ∧ n.2.2 = none := by
      rintro ⟨h, k, s⟩
      simp only [N, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq, Bool.not_eq_true']
      constructor
      · rintro ⟨h, ⟨hx, hp⟩, k, ⟨hk, hv⟩, rfl, rfl, rfl⟩; exact ⟨hx, hp, hk, hv, rfl⟩
      · rintro ⟨hx, hp, hk, hv, rfl⟩; exact ⟨h, ⟨hx, hp⟩, k, ⟨hk, hv⟩, rfl, rfl, rfl⟩
    let M := G.leaves.foldr max 0 + 1
    have hM : ∀ a ∈ G.leaves, a < M := fun a ha => Nat.lt_succ_of_le (len_le_foldr_max _ _ ha)
    obtain ⟨hH, hX, hr, hx⟩ := addLeaves_spec hs hG hM (N := N) (by
      intro n hn
      obtain ⟨⟨x, hx, hb⟩, hp, hk, hv, hs⟩ := (mN n).1 hn
      obtain ⟨c, hc, hd⟩ := (hL _ x hx hb).1.2 ⟨_, hk, hv⟩
      exact ⟨(P.mem_holdersBelow.1 hb).1, hp, c, hc, hd, by simp [hs]⟩)
    let w : LVal := fun a l => if l < M then decide (∃ h, G.owner l = some h ∧ a ∈ k h) else
      decide (∃ n : New, Encodable.decode (l - M) = some n ∧ a ∈ n.2.1)
    have sub : ∀ {k'}, k' ∈ fs.sublists → ∀ {l}, (∀ a, w a l = true ↔ a ∈ k') → kind fs w l = k' := by
      intro k' hk' l h
      have hs := List.mem_sublists.1 hk'
      have e : k'.filter (fun a => w a l) = k' := List.filter_eq_self.2 fun a ha => (h a).2 ha
      refine ((e ▸ hs.filter fun a => w a l).eq_of_length_le ?_).symm
      exact ((nd.filter _).subperm fun a ha => (h a).1 (List.mem_filter.1 ha).2).length_le
    refine ⟨_, w, hH, (compile_iff hH hr hx χ he hf0 fun x hx h hb k' hk' => ?_).1 hχ⟩
    have old : ∀ l ∈ G.leaves, G.owner l = some h →
        v.attr (Encodable.encode (k h)) h = true ∧ kind fs w l = k h := fun l hl ho =>
      have := hk h x hx hb ⟨l, hl, h, ho, P.self_mem_ups h⟩
      ⟨this.2, sub this.1 fun a => by simp [w, hM l hl, ho]⟩
    have new : ∀ n ∈ N, kind fs w (M + Encodable.encode n) = n.2.1 := fun n hn =>
      sub ((mN n).1 hn).2.2.1 fun a => by
        simp only [w, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, Encodable.encodek,
          Option.some.injEq, exists_eq_left', decide_eq_true_eq]
    constructor
    · intro hf
      cases hp : P.isPoint h
      · have hn : (h, k', none) ∈ N := (mN _).2 ⟨⟨x, hx, hb⟩, hp, hk', hf, rfl⟩
        exact ⟨_, mem_addLeaves.2 (.inr ⟨_, hn, rfl⟩), addLeaves_owner_new _, new _ hn⟩
      · obtain ⟨l, hl, hd⟩ := (hL h x hx hb).1.2 ⟨k', hk', hf⟩
        have ho := (den_iff_owner hs hG (hc x hx h hb) hl).1 hd
        obtain ⟨h1, h2⟩ := old l hl ho
        exact ⟨l, mem_addLeaves.2 (.inl hl), hX.owner l hl ▸ ho,
          h2.trans ((hL h x hx hb).2 hp _ (h2 ▸ mk w l) k' hk' h1 hf)⟩
    · rintro ⟨l, hl, ho, rfl⟩
      rcases mem_addLeaves.1 hl with hl | ⟨n, hn, rfl⟩
      · obtain ⟨h1, h2⟩ := old l hl (hX.owner l hl ▸ ho)
        exact h2 ▸ h1
      · obtain rfl := Option.some.inj ((addLeaves_owner_new n).symm.trans ho)
        exact new n hn ▸ ((mN n).1 hn).2.2.2.1
  · rintro ⟨G, w, hG, h⟩
    let v : Val := { val0 with
      attr := fun c h => decide (∃ l ∈ G.leaves, G.owner l = some h ∧ Encodable.encode (kind fs w l) = c) }
    have hv : ∀ h, Flags fs v G w h := fun h k _ => by simp [v]
    refine ⟨G, v, hG, (compile_iff hG (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl) χ he hf0
      fun _ _ h _ => hv h).2 h, fun h x hx hb => ⟨⟨fun ⟨l, hl, hd⟩ => ?_, fun ⟨k, hk, hf⟩ => ?_⟩,
        fun hp k hk k' hk' a b => ?_⟩⟩
    · exact ⟨_, mk w l, (hv h _ (mk w l)).2 ⟨l, hl, (den_iff_owner hs hG (hc x hx h hb) hl).1 hd, rfl⟩⟩
    · obtain ⟨l, hl, ho, -⟩ := (hv h k hk).1 hf
      exact ⟨l, hl, h, ho, P.self_mem_ups h⟩
    · obtain ⟨l, hl, ho, rfl⟩ := (hv h k hk).1 a
      obtain ⟨l', hl', ho', rfl⟩ := (hv h k' hk').1 b
      rw [(hG.own l hl h ho).2 hp, (hG.own l' hl' h ho').2 hp]

/-- Whether yes and whether no is a possible answer to the question `ψ` over the situations satisfying the premise `φ`;
both are `false` if there are none.  The result is `none` when the declared containment is not coherent or `φ` and `ψ`
do not meet the guard. -/
def possibleAnswers (P : Pres) (φ ψ : QF) : Option (Bool × Bool) :=
  if P.struct && guard P (.and φ ψ) then some (P.sat (test P (.and φ ψ)), P.sat (test P (.and φ (.not ψ)))) else none

theorem possibleAnswers_spec {φ ψ : QF} :
    (possibleAnswers P φ ψ = none ↔ ¬ (P.struct = true ∧ guard P (.and φ ψ) = true)) ∧
    ∀ yes no, possibleAnswers P φ ψ = some (yes, no) →
      (yes = true ↔ ∃ G w, P.Completes G ∧ φ.holds P G w ∧ ψ.holds P G w) ∧
      (no = true ↔ ∃ G w, P.Completes G ∧ φ.holds P G w ∧ ¬ ψ.holds P G w) := by
  refine ⟨by simp [possibleAnswers], fun yes no h => ?_⟩
  unfold possibleAnswers at h
  split at h
  · rename_i hg
    obtain ⟨hs, hg⟩ := Bool.and_eq_true_iff.1 hg
    cases h
    exact ⟨sat_test_iff hs hg, sat_test_iff hs (χ := .and φ (.not ψ)) hg⟩
  · cases h

end Cascade.Form.LeafClaim.PortionKinds
