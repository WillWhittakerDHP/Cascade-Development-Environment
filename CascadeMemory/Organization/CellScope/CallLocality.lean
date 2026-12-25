import Organization.CellScope
import Cascade.AskScoped

/-!
# Locality through the call closure of definitional laws

`fsemA` evaluates `.law i args` by looking up `L[i]?` and evaluating the body in `L.take i`: a law can call only
laws of smaller index, and a law nobody calls is never evaluated.  `Cascade.Reference.semanticAnswerA_congr` asks for
agreement at the keys of every law (`lawKeys I.laws`); here only the laws called count.

* `ckeys L φ`: the keys `φ` reads when law calls are followed as `fsemA` follows them (positional lookup,
  then the prefix `L.take i`);
* `reach n L env φ`: the pairs (key, description) at which `fsemA` can consult its supplier, law calls followed with
  their evaluated arguments and a quantifier ranging over the `n` declared descriptions; agreement at these pairs keeps
  every truth value (`fsemA_congr_reach`), and their keys are among `ckeys L φ` (`reach_keys`);
* `fsemA_congrC`, `possibleAnsA_congrC`, `semanticAnswerA_congrC`: locality with these keys;
* `ckeys_not_minimal`: the list can hold a key on which the truth value never depends;
* `ckeys_subset`, `relevantKeysC_subset`: these keys are among those of `Cascade.Reference.relevantKeys`;
* `semanticAnswer_congr_constituent`: two classifications give the same verdict when they agree on the `constituent`
  atoms at these keys and the candidates, whatever their perspectives, classes and listings;
* `cellScopeC`: the listing marker computed from these keys, and its soundness `listing_invariantC`,
  `cellScopeC_listed_sound`;
* `cellScopeC_listed_of_listed`: it says `listed` whenever `Spec.cellScope` does.
-/

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- The keys a formula reads, law calls followed as `fsemA` follows them: `.law i _` contributes
the call-closed keys of `L[i]`'s body inside `L.take i`; an out-of-range call contributes nothing. -/
def ckeys : List Law → Fml → List Key
  | _, .tt => []
  | _, .ff => []
  | L, .not p => ckeys L p
  | L, .and p q => ckeys L p ++ ckeys L q
  | L, .or p q => ckeys L p ++ ckeys L q
  | _, .denotes _ => []
  | _, .exists_ _ => []
  | _, .refIs _ _ => []
  | _, .coref _ _ => []
  | _, .attrIs _ _ _ => []
  | _, .constituent X _ => [.constituent X]
  | _, .member X _ => [.member X]
  | _, .inComponent X c _ => [.inComponent X c]
  | _, .reaches _ Y ℓ => [.reaches Y ℓ]
  | L, .law i _ =>
      match _hL : L[i]? with
      | some lw => ckeys (L.take i) lw.body
      | none => []
  | L, .allQ κ p => ckeys L κ ++ ckeys L p
  | L, .someQ κ p => ckeys L κ ++ ckeys L p
termination_by L φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem ckeys_law_some {L : List Law} {i : Nat} {args : List Tm} {lw : Law} (h : L[i]? = some lw) :
    ckeys L (.law i args) = ckeys (L.take i) lw.body := by
  rw [ckeys]; split <;> simp_all

theorem ckeys_law_none {L : List Law} {i : Nat} {args : List Tm} (h : L[i]? = none) :
    ckeys L (.law i args) = [] := by
  rw [ckeys]; split <;> simp_all

/-- The pairs (key, description) at which `fsemA` reads the supplier, `n` descriptions being declared.  An
unbound variable evaluates to description `0`; reports read no structural atom and so reach nothing. -/
def reach (n : ℕ) : List Law → List ℕ → Fml → List (Key × ℕ)
  | L, env, .not p => reach n L env p
  | L, env, .and p q => reach n L env p ++ reach n L env q
  | L, env, .or p q => reach n L env p ++ reach n L env q
  | _, env, .constituent X t => [(.constituent X, t.eval env)]
  | _, env, .member X t => [(.member X, t.eval env)]
  | _, env, .inComponent X c t => [(.inComponent X c, t.eval env)]
  | _, env, .reaches t Y ℓ => [(.reaches Y ℓ, t.eval env)]
  | L, env, .law i args =>
      match _hL : L[i]? with
      | some lw => reach n (L.take i) (args.map (Tm.eval env)) lw.body
      | none => []
  | L, env, .allQ κ p => (List.range n).flatMap fun x => reach n L (x :: env) κ ++ reach n L (x :: env) p
  | L, env, .someQ κ p => (List.range n).flatMap fun x => reach n L (x :: env) κ ++ reach n L (x :: env) p
  | _, _, _ => []
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The suppliers agree at the bearers `W` refers to through the pairs of `R`. -/
def AgreeReached (A A' : Atoms) (W : World) (R : List (Key × ℕ)) : Prop :=
  ∀ p ∈ R, ∀ b, W.ref p.2 = some b → (A.holds p.1 b ↔ A'.holds p.1 b)

theorem fsemA_congr_reach {A A' : Atoms} {n : ℕ} {W : World} (L : List Law) (env : List ℕ) (φ : Fml)
    (h : AgreeReached A A' W (reach n L env φ)) : fsemA A n W L env φ ↔ fsemA A' n W L env φ := by
  unfold AgreeReached at h
  induction L, env, φ using reach.induct with
  | case1 _ _ _ ih => rw [reach] at h; rw [fsemA, fsemA, ih h]
  | case2 _ _ _ _ ih₁ ih₂ | case3 _ _ _ _ ih₁ ih₂ =>
    simp only [reach, List.mem_append, or_imp, forall_and] at h
    rw [fsemA, fsemA, ih₁ h.1, ih₂ h.2]
  | case8 _ _ i args lw hL ih =>
    simp only [List.map_subtype, List.unattach_attach] at ih
    rw [reach] at h; rw [fsemA, fsemA]
    grind
  | case9 _ _ i args hL => rw [fsemA, fsemA]; grind
  | case10 _ _ _ _ ih₁ ih₂ | case11 _ _ _ _ ih₁ ih₂ =>
    simp only [reach, List.mem_flatMap, List.mem_range, List.mem_append] at h
    have hκ x hx := ih₁ x fun p hp => h p ⟨x, hx, .inl hp⟩
    have hp x hx := ih₂ x fun p hp => h p ⟨x, hx, .inr hp⟩
    rw [fsemA, fsemA]
    grind
  | case4 | case5 | case6 | case7 =>
    simp only [reach, List.mem_singleton, forall_eq, Atoms.holds] at h
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right (h b)
  | case12 _ _ φ => cases φ <;> simp_all [fsemA]

theorem reach_keys (n : ℕ) (L : List Law) (env : List ℕ) (φ : Fml) :
    ∀ p ∈ reach n L env φ, p.1 ∈ ckeys L φ := by
  induction L, env, φ using reach.induct
  case case12 => simp_all [reach]
  all_goals
    rw [reach, ckeys]
    try simp_all only [List.map_subtype, List.unattach_attach]
    grind

theorem fsemA_congrC {A A' : Atoms} {nDesc : Nat} {W : World} (L : List Law) (env : List Nat) (φ : Fml)
    (h : AgreeAt A A' W (ckeys L φ)) : fsemA A nDesc W L env φ ↔ fsemA A' nDesc W L env φ :=
  fsemA_congr_reach L env φ fun p hp b hb => h p.1 (reach_keys _ _ _ _ p hp) _ b hb

theorem ckeys_not_minimal (L : List Law) (X : Nat) (t : Tm) :
    .constituent X ∈ ckeys L (.or .tt (.constituent X t)) ∧
      ∀ A nDesc W env, fsemA A nDesc W L env (.or .tt (.constituent X t)) := by
  simp [ckeys, fsemA]

theorem ckeys_subset : ∀ (L : List Law) (φ : Fml), ∀ k ∈ ckeys L φ, k ∈ φ.keys ++ lawKeys L
  | L, .tt, k, hk => by simp [ckeys] at hk
  | L, .ff, k, hk => by simp [ckeys] at hk
  | L, .not p, k, hk => by
    rw [ckeys] at hk; simpa [Fml.keys] using ckeys_subset L p k hk
  | L, .and p q, k, hk => by
    rw [ckeys] at hk
    rcases List.mem_append.1 hk with hk | hk
    · have := ckeys_subset L p k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
    · have := ckeys_subset L q k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
  | L, .or p q, k, hk => by
    rw [ckeys] at hk
    rcases List.mem_append.1 hk with hk | hk
    · have := ckeys_subset L p k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
    · have := ckeys_subset L q k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
  | L, .denotes _, k, hk => by simp [ckeys] at hk
  | L, .exists_ _, k, hk => by simp [ckeys] at hk
  | L, .refIs _ _, k, hk => by simp [ckeys] at hk
  | L, .coref _ _, k, hk => by simp [ckeys] at hk
  | L, .attrIs _ _ _, k, hk => by simp [ckeys] at hk
  | L, .constituent X _, k, hk => by simp [ckeys] at hk; simp [Fml.keys, hk]
  | L, .member X _, k, hk => by simp [ckeys] at hk; simp [Fml.keys, hk]
  | L, .inComponent X c _, k, hk => by simp [ckeys] at hk; simp [Fml.keys, hk]
  | L, .reaches _ Y ℓ, k, hk => by simp [ckeys] at hk; simp [Fml.keys, hk]
  | L, .law i args, k, hk => by
    cases hL : L[i]? with
    | none => rw [ckeys_law_none hL] at hk; simp at hk
    | some lw =>
      have := (List.getElem?_eq_some_iff.mp hL).1
      rw [ckeys_law_some hL] at hk
      have h2 := ckeys_subset (L.take i) lw.body k hk
      refine List.mem_append_right _ ?_
      rcases List.mem_append.1 h2 with h2 | h2
      · exact body_keys_subset hL k h2
      · exact lawKeys_take_subset L i k h2
  | L, .allQ κ p, k, hk => by
    rw [ckeys] at hk
    rcases List.mem_append.1 hk with hk | hk
    · have := ckeys_subset L κ k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
    · have := ckeys_subset L p k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
  | L, .someQ κ p, k, hk => by
    rw [ckeys] at hk
    rcases List.mem_append.1 hk with hk | hk
    · have := ckeys_subset L κ k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
    · have := ckeys_subset L p k hk
      simp only [Fml.keys, List.mem_append] at this ⊢; tauto
termination_by L φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The keys a question can read, law calls followed: presupposition, body and constraints, each
with the laws it calls (transitively, positionally), and no other law. -/
def relevantKeysC (I : InputA) (q : Question) : List Key :=
  ckeys I.laws q.presup ++ ckeys I.laws q.body ++ I.constraints.flatMap (ckeys I.laws)

theorem relevantKeysC_subset (I : InputA) (q : Question) :
    ∀ k ∈ relevantKeysC I q, k ∈ relevantKeys I q := by
  intro k hk
  simp only [relevantKeysC, List.mem_append, List.mem_flatMap] at hk
  simp only [relevantKeys, List.mem_append, List.mem_flatMap]
  rcases hk with (hk | hk) | ⟨c, hc, hk⟩
  · have := ckeys_subset _ _ k hk; simp only [List.mem_append] at this; tauto
  · have := ckeys_subset _ _ k hk; simp only [List.mem_append] at this; tauto
  · have := ckeys_subset _ _ k hk; simp only [List.mem_append] at this
    rcases this with h | h
    · exact Or.inl (Or.inr ⟨c, hc, h⟩)
    · exact Or.inr h

/-- The pairs reached by the presupposition, the body and the constraints. -/
def reached (I : InputA) (q : Question) : List (Key × ℕ) :=
  reach I.nDesc I.laws [] q.presup ++ reach I.nDesc I.laws [] q.body ++
    I.constraints.flatMap (reach I.nDesc I.laws [])

theorem admissibleA_congr_reach {A A' : Atoms} {I : InputA} {q : Question} {W : World}
    (h : AgreeReached A A' W (reached I q)) (hW : AdmissibleA A I W) :
    AdmissibleA A' I W ∧ answerOfA A I q W = answerOfA A' I q W := by
  simp only [reached, AgreeReached, List.mem_append, List.mem_flatMap, or_imp, forall_and] at h
  refine ⟨⟨hW.dom, hW.exist, fun c hc => (fsemA_congr_reach _ _ _ fun p hp =>
    h.2 p ⟨c, hc, hp⟩).1 (hW.cons c hc), hW.rep⟩, ?_⟩
  unfold answerOfA
  rw [propext (fsemA_congr_reach _ _ _ h.1.1), propext (fsemA_congr_reach _ _ _ h.1.2)]

theorem reached_keys {I : InputA} {q : Question} {p : Key × ℕ} (hp : p ∈ reached I q) :
    p.1 ∈ relevantKeysC I q := by
  simp only [reached, relevantKeysC, List.mem_append, List.mem_flatMap] at hp ⊢
  exact hp.imp (.imp (reach_keys _ _ _ _ p) (reach_keys _ _ _ _ p)) fun ⟨c, hc, h⟩ => ⟨c, hc, reach_keys _ _ _ _ p h⟩

theorem possibleAnsA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) (a : Ans) :
    PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
  constructor <;> rintro ⟨W, hW, rfl⟩
  · obtain ⟨h', e⟩ := admissibleA_congr_reach (fun p hp b hb =>
      h p.1 (reached_keys hp) b (hW.ref_mem_candBearers hb)) hW
    exact ⟨W, h', e.symm⟩
  · obtain ⟨h', e⟩ := admissibleA_congr_reach (fun p hp b hb =>
      (h p.1 (reached_keys hp) b (hW.ref_mem_candBearers hb)).symm) hW
    exact ⟨W, h', e.symm⟩

theorem semanticAnswerA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp := possibleAnsA_congrC h
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]

/-- `Cascade.Reference.semanticAnswerA_congr` is the corollary with the larger key set. -/
example {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q :=
  semanticAnswerA_congrC fun k hk b hb => h k (relevantKeysC_subset I q k hk) b hb

theorem semanticAnswer_congr_constituent {S S' : Spec} {I : Input} {q : Question}
    (h : ∀ k ∈ relevantKeysC I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.org.atoms.constituent k.whole b ↔ S'.org.atoms.constituent k.whole b)) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k hk b hb => ?_
  have e := h k hk b hb
  cases k with
  | constituent X => exact e
  | member X => exact (S.member_iff_constituent X b).trans (e.trans (S'.member_iff_constituent X b).symm)
  | inComponent X c => exact iff_of_false (S.not_inComponent X c b) (S'.not_inComponent X c b)
  | reaches Y ℓ => exact (S.reaches_iff_constituent b Y ℓ).trans (e.trans (S'.reaches_iff_constituent b Y ℓ).symm)

/-! ## The marker with law calls followed -/

variable (S : Spec)

theorem listing_invariantC {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  semanticAnswer_congr_constituent fun k hk' b hb' =>
    h.holds_agree (k := .constituent k.whole) (hk k hk') (hb b hb')

/-- Perspectives read, computed from the call-closed keys. -/
def readPerspsC (I : Input) (q : Question) : List Nat :=
  (((relevantKeysC I.toA q).map Key.whole).flatMap (fun X =>
    if X = 0 then List.range S.np
    else if X ≤ S.np then [X - 1]
    else if X < S.classBlobBound then [S.ks.getD (X - 1 - S.np) 0] else [])).dedup

def gapsC (I : Input) (q : Question) : List (Nat × List Nat) :=
  ((readPerspsC S I q).map (fun p => (p, ((I.toA.candBearers).filter (fun b => !S.inPersp p b)).dedup))).filter
    (fun pr => pr.2 ≠ [])

/-- The listing marker with law calls followed: as `Spec.cellScope`, but reading only the laws the question and
the constraints call. -/
def cellScopeC (I : Input) (q : Question) : CellScope :=
  let un := ((I.toA.candBearers).filter (fun b => !S.bs.contains b)).dedup
  let cells := (((relevantKeysC I.toA q).map Key.whole).filter (fun X => !decide (X < S.classBlobBound))).dedup
  if un ≠ [] then .unlisted un
  else if cells ≠ [] then .cellBlobs cells
  else if gapsC S I q ≠ [] then .unclassifiedAlong (gapsC S I q)
  else .listed

theorem cellScopeC_listed {I : Input} {q : Question} (h : cellScopeC S I q = .listed) :
    (∀ b ∈ I.toA.candBearers, b ∈ S.bs) ∧ ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound := by
  unfold cellScopeC at h
  simp only at h
  split at h
  · cases h
  · rename_i hun
    split at h
    · cases h
    · rename_i hcell
      split at h
      · cases h
      refine ⟨fun b hb => ?_, fun k hk => ?_⟩
      · by_contra hn
        apply hun
        intro he
        have : b ∈ ((I.toA.candBearers).filter (fun b => !S.bs.contains b)).dedup :=
          List.mem_dedup.2 (List.mem_filter.2 ⟨hb, by simpa using hn⟩)
        rw [he] at this; simp at this
      · by_contra hn
        apply hcell
        intro he
        have : k.whole ∈ (((relevantKeysC I.toA q).map Key.whole).filter
            (fun X => !decide (X < S.classBlobBound))).dedup :=
          List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_map_of_mem hk, by simpa using hn⟩)
        rw [he] at this; simp at this

theorem cellScopeC_listed_sound {I : Input} {q : Question} (h : cellScopeC S I q = .listed)
    {S' : Spec} (hS : Spec.ListingExtension S S') :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  obtain ⟨hb, hk⟩ := cellScopeC_listed S h
  exact listing_invariantC hS I q hb hk

theorem cellScopeC_listed_of_listed {I : Input} {q : Question} (h : S.cellScope I q = .listed) :
    cellScopeC S I q = .listed := by
  have hcov := S.cellScope_listed_covered h
  obtain ⟨hb, hk⟩ := S.cellScope_listed h
  unfold cellScopeC
  simp only
  have hun : ((I.toA.candBearers).filter (fun b => !S.bs.contains b)).dedup = [] := by
    rw [List.dedup_eq_nil, List.filter_eq_nil_iff]
    intro b hb'; simpa using hb b hb'
  have hcell : (((relevantKeysC I.toA q).map Key.whole).filter
      (fun X => !decide (X < S.classBlobBound))).dedup = [] := by
    rw [List.dedup_eq_nil, List.filter_eq_nil_iff]
    intro X hX
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hX
    simpa using hk k (relevantKeysC_subset _ _ k hk')
  have hgap : gapsC S I q = [] := by
    unfold gapsC
    rw [List.filter_eq_nil_iff]
    intro pr hpr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hpr
    have hp' : p ∈ S.readPersps I q := by
      unfold readPerspsC at hp; unfold Spec.readPersps
      rw [List.mem_dedup, List.mem_flatMap] at hp ⊢
      obtain ⟨X, hX, hpX⟩ := hp
      obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hX
      exact ⟨k.whole, List.mem_map_of_mem (relevantKeysC_subset _ _ k hk'), hpX⟩
    simp only [ne_eq, decide_eq_true_eq, Decidable.not_not]
    rw [List.dedup_eq_nil, List.filter_eq_nil_iff]
    intro b hb'
    simp [hcov p hp' b hb']
  rw [if_neg (by simpa using hun), if_neg (by simpa using hcell), if_neg (by simpa using hgap)]

end Cascade.Organization.CellScope.Listing
