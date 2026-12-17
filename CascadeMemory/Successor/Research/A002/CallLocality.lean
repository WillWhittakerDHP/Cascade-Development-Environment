import Organization.CellScope
import Cascade.AskScoped

/-!
# A002 — locality through the call closure of definitional laws

`fsemA` (Cascade/Reference.lean) evaluates `.law i args` by looking up `L[i]?` and evaluating the body
in `L.take i`: a law can call only laws of smaller index, and a law nobody calls is never evaluated.
The release's locality theorem `Cascade.Reference.semanticAnswerA_congr` nevertheless asks for
agreement at the keys of *every* law (`lawKeys I.laws`).  Here:

* `A002.ckeys L φ` — the keys `φ` reads when law calls are followed exactly as `fsemA` follows them
  (positional lookup, then the prefix `L.take i`);
* `A002.fsemA_congrC` / `A002.semanticAnswerA_congrC` — locality with these keys;
* `A002.ckeys_subset`, `A002.relevantKeysC_subset` — the new key set is contained in the release's;
* `A002.cellScopeC` — the listing marker computed from the sharpened keys, and its soundness
  `A002.listing_invariantC`, `A002.cellScopeC_listed_sound`;
* `A002.cellScopeC_listed_of_listed` — the sharpened marker says `listed` whenever the release's does.
-/

namespace A002
open Cascade Cascade.Reference Organization.CellGen

/-- **The keys a formula reads, law calls followed** as `fsemA` follows them: `.law i _` contributes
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

/-- **Locality through the call closure.** -/
theorem fsemA_congrC {A A' : Atoms} {nDesc : Nat} {W : World} :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), AgreeAt A A' W (ckeys L φ) →
      (fsemA A nDesc W L env φ ↔ fsemA A' nDesc W L env φ)
  | L, env, .tt, _ => by rw [fsemA, fsemA]
  | L, env, .ff, _ => by rw [fsemA, fsemA]
  | L, env, .not p, h => by
    rw [ckeys] at h
    rw [fsemA, fsemA, fsemA_congrC L env p h]
  | L, env, .and p q, h => by
    rw [ckeys] at h
    rw [fsemA, fsemA, fsemA_congrC L env p (h.mono fun _ hk => List.mem_append_left _ hk),
      fsemA_congrC L env q (h.mono fun _ hk => List.mem_append_right _ hk)]
  | L, env, .or p q, h => by
    rw [ckeys] at h
    rw [fsemA, fsemA, fsemA_congrC L env p (h.mono fun _ hk => List.mem_append_left _ hk),
      fsemA_congrC L env q (h.mono fun _ hk => List.mem_append_right _ hk)]
  | L, env, .denotes t, _ => by rw [fsemA, fsemA]
  | L, env, .exists_ b, _ => by rw [fsemA, fsemA]
  | L, env, .refIs t b, _ => by rw [fsemA, fsemA]
  | L, env, .coref t u, _ => by rw [fsemA, fsemA]
  | L, env, .attrIs a t v, _ => by rw [fsemA, fsemA]
  | L, env, .constituent X t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.constituent X) (by simp [ckeys]) _ b hb
  | L, env, .member X t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.member X) (by simp [ckeys]) _ b hb
  | L, env, .inComponent X c t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.inComponent X c) (by simp [ckeys]) _ b hb
  | L, env, .reaches t Y ℓ, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.reaches Y ℓ) (by simp [ckeys]) _ b hb
  | L, env, .law i args, h => by
    rw [fsemA, fsemA]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      rw [ckeys_law_some hL] at h
      exact fsemA_congrC (L.take i) _ lw.body h
    · exact Iff.rfl
  | L, env, .allQ κ p, h => by
    rw [ckeys] at h
    rw [fsemA, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsemA_congrC L _ κ (h.mono fun _ hk => List.mem_append_left _ hk))
      (fsemA_congrC L _ p (h.mono fun _ hk => List.mem_append_right _ hk))
  | L, env, .someQ κ p, h => by
    rw [ckeys] at h
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsemA_congrC L _ κ (h.mono fun _ hk => List.mem_append_left _ hk))
      (fsemA_congrC L _ p (h.mono fun _ hk => List.mem_append_right _ hk))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- **The call-closed keys are among the release's keys** (the formula's own keys and those of all laws). -/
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

/-- **The keys a question can read, law calls followed**: presupposition, body and constraints, each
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

/-- **Locality of possible answers, law calls followed.** -/
theorem possibleAnsA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) (a : Ans) :
    PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
  have trans : ∀ {B B' : Atoms} {W : World}, AdmissibleA B I W →
      (∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (B.holds k b ↔ B'.holds k b)) →
      AdmissibleA B' I W ∧ answerOfA B I q W = answerOfA B' I q W := by
    intro B B' W hW hBB
    have hA : AgreeAt B B' W (relevantKeysC I q) := fun k hk d b hb =>
      hBB k hk b (hW.ref_mem_candBearers hb)
    have ep : fsemA B I.nDesc W I.laws [] q.presup ↔ fsemA B' I.nDesc W I.laws [] q.presup :=
      fsemA_congrC I.laws [] _ (hA.mono fun k hk => by simp [relevantKeysC, hk])
    have eb : fsemA B I.nDesc W I.laws [] q.body ↔ fsemA B' I.nDesc W I.laws [] q.body :=
      fsemA_congrC I.laws [] _ (hA.mono fun k hk => by simp [relevantKeysC, hk])
    have ec : ∀ c ∈ I.constraints, (fsemA B I.nDesc W I.laws [] c ↔ fsemA B' I.nDesc W I.laws [] c) :=
      fun c hc => fsemA_congrC I.laws [] _ (hA.mono fun k hk => by
        simp only [relevantKeysC, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨c, hc, hk⟩)
    refine ⟨⟨hW.dom, hW.exist, fun c hc => (ec c hc).1 (hW.cons c hc), hW.rep⟩, ?_⟩
    unfold answerOfA
    rw [propext ep, propext eb]
  have hsym : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A'.holds k b ↔ A.holds k b) :=
    fun k hk b hb => (h k hk b hb).symm
  constructor
  · rintro ⟨W, hW, ha⟩
    obtain ⟨hW', he⟩ := trans hW h
    exact ⟨W, hW', he ▸ ha⟩
  · rintro ⟨W, hW, ha⟩
    obtain ⟨hW', he⟩ := trans hW hsym
    exact ⟨W, hW', he ▸ ha⟩

/-- **Locality of the verdict, law calls followed**: agreement at the call-closed relevant keys, at the
candidate bearers, gives the same verdict.  Sharpens `Cascade.Reference.semanticAnswerA_congr`
(`relevantKeysC_subset`). -/
theorem semanticAnswerA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp := possibleAnsA_congrC h
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]

/-- The release's theorem is the corollary with the larger key set. -/
example {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q :=
  semanticAnswerA_congrC fun k hk b hb => h k (relevantKeysC_subset I q k hk) b hb

/-! ## The sharpened marker -/

variable (S : Spec)

/-- **Listing invariance, law calls followed.** -/
theorem listing_invariantC {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congrC (fun k hk' b hb' => h.holds_agree (hk k hk') (hb b hb'))

/-- Perspectives read, computed from the call-closed keys. -/
def readPerspsC (I : Input) (q : Question) : List Nat :=
  (((relevantKeysC I.toA q).map Key.whole).flatMap (fun X =>
    if X = 0 then List.range S.np
    else if X ≤ S.np then [X - 1]
    else if X < S.classBlobBound then [S.ks.getD (X - 1 - S.np) 0] else [])).dedup

def gapsC (I : Input) (q : Question) : List (Nat × List Nat) :=
  ((readPerspsC S I q).map (fun p => (p, ((I.toA.candBearers).filter (fun b => !S.inPersp p b)).dedup))).filter
    (fun pr => pr.2 ≠ [])

/-- **The sharpened listing marker**: as `Spec.cellScope`, but reading only the laws the question and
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

/-- **Soundness of the sharpened marker**: `listed` implies the verdict is the same over every listing
extension. -/
theorem cellScopeC_listed_sound {I : Input} {q : Question} (h : cellScopeC S I q = .listed)
    {S' : Spec} (hS : Spec.ListingExtension S S') :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  obtain ⟨hb, hk⟩ := cellScopeC_listed S h
  exact listing_invariantC hS I q hb hk

/-- **The sharpened marker is no more conservative than the release's**: whenever `cellScope` says
`listed`, so does `cellScopeC`. -/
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

end A002
