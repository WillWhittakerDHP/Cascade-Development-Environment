import Cascade.Reference

/-!
# Cascade.Reference.Supplier — certified finite suppliers of the structural relations

The meaning of reference questions is parametric in an atom supplier (`Cascade.Reference.Atoms`).
This module makes suppliers finite and executable.

* **Keys.**  A structural atom of a formula is read at one *key* — `constituent X`, `member X`,
  `inComponent X c` or `reaches Y ℓ` — and one bearer (`Key`, `Atoms.holds`).  A supplier is
  determined by what it says at every key and bearer (`Atoms.ext_holds`).
* **Deciders.**  A decider is a declared number of wholes (the vocabulary of whole names) and a
  Boolean test at every key and bearer.  It *decides* a supplier when the test is true exactly where
  the supplier's relation holds (`Decider.Decides`); every decider decides exactly one supplier
  (`Decider.decides_toAtoms`, `Decider.Decides.eq_toAtoms`).
* **Atom tables.**  A finite list of (key, bearer) entries with declared wholes denotes the
  supplier that holds exactly at its entries (`AtomTable.toAtoms`) and is decided by membership
  (`AtomTable.decides`).  **Admission** (`AtomTable.problems`) lists every entry whose whole name
  is not declared; it is empty exactly when every entry is in the declared vocabulary
  (`AtomTable.problems_eq_nil_iff`).  A bad entry is reported, never discarded.
* **Locality.**  A formula reads a supplier only at the keys it mentions, its laws included, and
  only at bearers that descriptions refer to (`fsemA_congr`); so two suppliers that agree there,
  at the candidate bearers of the declared descriptions, give every question the same verdict
  (`semanticAnswerA_congr`).  This is what makes a question's *relevant* tuples finite.
-/

namespace Cascade

namespace Reference

theorem possSemA_has (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    (possSemA A I q).has a = true ↔ PossibleAnsA A I q a := by
  cases a <;> simp [possSemA, Poss.has]

/-! ## Keys -/

/-- **A structural key**: the part of a structural atom that is not the bearer. -/
inductive Key where
  | constituent (X : Nat)
  | member (X : Nat)
  | inComponent (X c : Nat)
  | reaches (Y ℓ : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The whole a key names. -/
def Key.whole : Key → Nat
  | .constituent X => X
  | .member X => X
  | .inComponent X _ => X
  | .reaches Y _ => Y

/-- What a supplier says at a key and a bearer. -/
def Atoms.holds (A : Atoms) : Key → Nat → Prop
  | .constituent X, b => A.constituent X b
  | .member X, b => A.member X b
  | .inComponent X c, b => A.inComponent X c b
  | .reaches Y ℓ, b => A.reaches b Y ℓ

/-- The supplier that holds exactly where `P` does. -/
def Atoms.ofHolds (P : Key → Nat → Prop) : Atoms where
  constituent X b := P (.constituent X) b
  member X b := P (.member X) b
  inComponent X c b := P (.inComponent X c) b
  reaches b Y ℓ := P (.reaches Y ℓ) b

@[simp] theorem Atoms.holds_ofHolds (P : Key → Nat → Prop) (k : Key) (b : Nat) :
    (Atoms.ofHolds P).holds k b ↔ P k b := by
  cases k <;> rfl

/-- A supplier is determined by what it says at every key and bearer. -/
theorem Atoms.ext_holds {A A' : Atoms} (h : ∀ k b, A.holds k b ↔ A'.holds k b) : A = A' := by
  rcases A with ⟨c, m, i, r⟩
  rcases A' with ⟨c', m', i', r'⟩
  have h1 : c = c' := funext fun X => funext fun b => propext (h (.constituent X) b)
  have h2 : m = m' := funext fun X => funext fun b => propext (h (.member X) b)
  have h3 : i = i' := funext fun X => funext fun c => funext fun b => propext (h (.inComponent X c) b)
  have h4 : r = r' := funext fun b => funext fun Y => funext fun ℓ => propext (h (.reaches Y ℓ) b)
  subst h1 h2 h3 h4; rfl

/-! ## Deciders -/

/-- **A decider** of the structural relations: the declared whole names `0 … wholes - 1`, and a
Boolean test at every key and bearer. -/
structure Decider where
  wholes : Nat
  test : Key → Nat → Bool

/-- **`D` decides `A`**: the test is true exactly where `A` holds. -/
def Decider.Decides (D : Decider) (A : Atoms) : Prop := ∀ k b, D.test k b = true ↔ A.holds k b

/-- The supplier a decider decides. -/
def Decider.toAtoms (D : Decider) : Atoms := Atoms.ofHolds (fun k b => D.test k b = true)

theorem Decider.decides_toAtoms (D : Decider) : D.Decides D.toAtoms := fun k b => by
  simp [Decider.toAtoms]

/-- A decider decides one supplier. -/
theorem Decider.Decides.eq_toAtoms {D : Decider} {A : Atoms} (h : D.Decides A) : A = D.toAtoms :=
  Atoms.ext_holds fun k b => by rw [← h k b, D.decides_toAtoms k b]

/-! ## Atom tables -/

/-- **An atom table**: declared whole names `0 … wholes - 1` and the (key, bearer) entries at which
the structural relations hold.  Every other tuple fails. -/
structure AtomTable where
  wholes : Nat
  entries : List (Key × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The supplier a table denotes: it holds exactly at the entries. -/
def AtomTable.toAtoms (T : AtomTable) : Atoms := Atoms.ofHolds (fun k b => (k, b) ∈ T.entries)

/-- The decider of a table: membership of the entry. -/
def AtomTable.decider (T : AtomTable) : Decider := ⟨T.wholes, fun k b => T.entries.contains (k, b)⟩

theorem AtomTable.decides (T : AtomTable) : T.decider.Decides T.toAtoms := fun k b => by
  simp [AtomTable.decider, AtomTable.toAtoms]

/-- Every entry names a declared whole. -/
def AtomTable.InVocabulary (T : AtomTable) : Prop := ∀ e ∈ T.entries, e.1.whole < T.wholes

/-- **Admission of a table**: the entries whose whole name is not declared, each reported. -/
def AtomTable.problems (T : AtomTable) : List (Key × Nat) :=
  T.entries.filter (fun e => !decide (e.1.whole < T.wholes))

theorem AtomTable.problems_eq_nil_iff (T : AtomTable) : T.problems = [] ↔ T.InVocabulary := by
  simp [AtomTable.problems, AtomTable.InVocabulary, List.filter_eq_nil_iff]

/-- A reported problem is an entry of the table outside the declared vocabulary. -/
theorem AtomTable.mem_problems (T : AtomTable) (e : Key × Nat) :
    e ∈ T.problems ↔ e ∈ T.entries ∧ T.wholes ≤ e.1.whole := by
  simp [AtomTable.problems]

/-! ## Keys a formula reads -/

/-- The keys of the structural atoms of a formula (law calls are not followed). -/
def _root_.Cascade.Fml.keys : Fml → List Key
  | .tt => []
  | .ff => []
  | .not p => p.keys
  | .and p q => p.keys ++ q.keys
  | .or p q => p.keys ++ q.keys
  | .denotes _ => []
  | .exists_ _ => []
  | .refIs _ _ => []
  | .coref _ _ => []
  | .attrIs _ _ _ => []
  | .constituent X _ => [.constituent X]
  | .member X _ => [.member X]
  | .inComponent X c _ => [.inComponent X c]
  | .reaches _ Y ℓ => [.reaches Y ℓ]
  | .law _ _ => []
  | .allQ κ p => κ.keys ++ p.keys
  | .someQ κ p => κ.keys ++ p.keys

/-- The keys of the bodies of a list of laws. -/
def lawKeys (L : List Law) : List Key := L.flatMap (fun lw => lw.body.keys)

theorem lawKeys_take_subset (L : List Law) (i : Nat) : ∀ k ∈ lawKeys (L.take i), k ∈ lawKeys L := by
  intro k hk
  simp only [lawKeys, List.mem_flatMap] at hk ⊢
  obtain ⟨lw, hlw, hk⟩ := hk
  exact ⟨lw, List.mem_of_mem_take hlw, hk⟩

theorem body_keys_subset {L : List Law} {i : Nat} {lw : Law} (h : L[i]? = some lw) :
    ∀ k ∈ lw.body.keys, k ∈ lawKeys L := by
  intro k hk
  simp only [lawKeys, List.mem_flatMap]
  exact ⟨lw, List.mem_of_getElem? h, hk⟩

theorem mem_append3_left {a b c : List Key} {k : Key} (hk : k ∈ a ++ c) : k ∈ a ++ b ++ c := by
  simp only [List.mem_append] at hk ⊢; rcases hk with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem mem_append3_right {a b c : List Key} {k : Key} (hk : k ∈ b ++ c) : k ∈ a ++ b ++ c := by
  simp only [List.mem_append] at hk ⊢; rcases hk with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- `A` and `A'` say the same at the keys `ks`, at every bearer some description refers to in `W`. -/
def AgreeAt (A A' : Atoms) (W : World) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ∀ d b, W.ref d = some b → (A.holds k b ↔ A'.holds k b)

theorem AgreeAt.mono {A A' : Atoms} {W : World} {ks ks' : List Key} (h : AgreeAt A A' W ks)
    (hs : ∀ k ∈ ks', k ∈ ks) : AgreeAt A A' W ks' :=
  fun k hk => h k (hs k hk)

/-- **Locality of the structural relations**: a formula reads a supplier only at the keys it
mentions (its laws included) and only at bearers referred to. -/
theorem fsemA_congr {A A' : Atoms} {nDesc : Nat} {W : World} :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), AgreeAt A A' W (φ.keys ++ lawKeys L) →
      (fsemA A nDesc W L env φ ↔ fsemA A' nDesc W L env φ)
  | L, env, .tt, _ => by rw [fsemA, fsemA]
  | L, env, .ff, _ => by rw [fsemA, fsemA]
  | L, env, .not p, h => by
    rw [fsemA, fsemA, fsemA_congr L env p h]
  | L, env, .and p q, h => by
    rw [fsemA, fsemA, fsemA_congr L env p (h.mono fun _ => mem_append3_left),
      fsemA_congr L env q (h.mono fun _ => mem_append3_right)]
  | L, env, .or p q, h => by
    rw [fsemA, fsemA, fsemA_congr L env p (h.mono fun _ => mem_append3_left),
      fsemA_congr L env q (h.mono fun _ => mem_append3_right)]
  | L, env, .denotes t, _ => by rw [fsemA, fsemA]
  | L, env, .exists_ b, _ => by rw [fsemA, fsemA]
  | L, env, .refIs t b, _ => by rw [fsemA, fsemA]
  | L, env, .coref t u, _ => by rw [fsemA, fsemA]
  | L, env, .attrIs a t v, _ => by rw [fsemA, fsemA]
  | L, env, .constituent X t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.constituent X) (by simp [Fml.keys]) _ b hb
  | L, env, .member X t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.member X) (by simp [Fml.keys]) _ b hb
  | L, env, .inComponent X c t, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.inComponent X c) (by simp [Fml.keys]) _ b hb
  | L, env, .reaches t Y ℓ, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun b => and_congr_right fun hb =>
      h (.reaches Y ℓ) (by simp [Fml.keys]) _ b hb
  | L, env, .law i args, h => by
    rw [fsemA, fsemA]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      refine fsemA_congr (L.take i) _ lw.body (h.mono ?_)
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact List.mem_append_right _ (body_keys_subset hL k hk)
      · exact List.mem_append_right _ (lawKeys_take_subset L i k hk)
    · exact Iff.rfl
  | L, env, .allQ κ p, h => by
    rw [fsemA, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsemA_congr L _ κ (h.mono fun _ => mem_append3_left))
      (fsemA_congr L _ p (h.mono fun _ => mem_append3_right))
  | L, env, .someQ κ p, h => by
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsemA_congr L _ κ (h.mono fun _ => mem_append3_left))
      (fsemA_congr L _ p (h.mono fun _ => mem_append3_right))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-! ## Relevant keys and bearers of a question -/

/-- The keys a question can read: those of its presupposition and body, of the constraints and of
the bodies of the laws. -/
def relevantKeys (I : InputA) (q : Question) : List Key :=
  q.presup.keys ++ q.body.keys ++ I.constraints.flatMap Fml.keys ++ lawKeys I.laws

/-- The candidate bearers of the declared descriptions. -/
def InputA.candBearers (I : InputA) : List Nat :=
  (List.range I.nDesc).flatMap (fun d => (I.candOf d).filterMap id)

/-- In an admissible interpretation every referent is a candidate bearer of a declared
description. -/
theorem AdmissibleA.ref_mem_candBearers {A : Atoms} {I : InputA} {W : World} (hW : AdmissibleA A I W)
    {d b : Nat} (h : W.ref d = some b) : b ∈ I.candBearers := by
  have hd := hW.dom d
  rw [h] at hd
  simp only [InputA.candBearers, List.mem_flatMap, List.mem_range, List.mem_filterMap, id_eq]
  by_cases hlt : d < I.nDesc
  · exact ⟨d, hlt, some b, hd, rfl⟩
  · simp [InputA.candOf, hlt] at hd

/-- **Locality of possible answers**: suppliers that agree at the relevant keys, at the candidate
bearers of the declared descriptions, have the same possible answers. -/
theorem possibleAnsA_congr {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) (a : Ans) :
    PossibleAnsA A I q a ↔ PossibleAnsA A' I q a := by
  have sub : ∀ φ ∈ [q.presup, q.body] ++ I.constraints, ∀ k ∈ φ.keys ++ lawKeys I.laws,
      k ∈ relevantKeys I q := by
    intro φ hφ k hk
    simp only [relevantKeys, List.mem_append, List.mem_flatMap] at hk ⊢
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hφ
    rcases hk with hk | hk
    · rcases hφ with rfl | rfl | hφ
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr ⟨φ, hφ, hk⟩)
    · exact Or.inr hk
  have trans : ∀ {B B' : Atoms} {W : World}, AdmissibleA B I W →
      (∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (B.holds k b ↔ B'.holds k b)) →
      AdmissibleA B' I W ∧ answerOfA B I q W = answerOfA B' I q W := by
    intro B B' W hW hBB
    have hA : AgreeAt B B' W (relevantKeys I q) := fun k hk d b hb =>
      hBB k hk b (hW.ref_mem_candBearers hb)
    have e : ∀ φ ∈ [q.presup, q.body] ++ I.constraints,
        (fsemA B I.nDesc W I.laws [] φ ↔ fsemA B' I.nDesc W I.laws [] φ) :=
      fun φ hφ => fsemA_congr I.laws [] φ (hA.mono (sub φ hφ))
    refine ⟨⟨hW.dom, hW.exist, fun c hc => (e c (by simp [hc])).1 (hW.cons c hc), hW.rep⟩, ?_⟩
    unfold answerOfA
    rw [propext (e q.presup (by simp)), propext (e q.body (by simp))]
  have hsym : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A'.holds k b ↔ A.holds k b) :=
    fun k hk b hb => (h k hk b hb).symm
  constructor
  · rintro ⟨W, hW, ha⟩
    obtain ⟨hW', he⟩ := trans hW h
    exact ⟨W, hW', he ▸ ha⟩
  · rintro ⟨W, hW, ha⟩
    obtain ⟨hW', he⟩ := trans hW hsym
    exact ⟨W, hW', he ▸ ha⟩

/-- **Locality of the verdict**: suppliers that agree at the relevant keys, at the candidate
bearers of the declared descriptions, give the same verdict. -/
theorem semanticAnswerA_congr {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp := possibleAnsA_congr h
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]

end Reference
end Cascade
