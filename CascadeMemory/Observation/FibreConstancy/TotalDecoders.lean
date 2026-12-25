import Cascade.Observation

/-!
# Total decoders: existence, uniqueness and logical strength

A total decoder gives an answer at every outcome, realized or not.  One exists exactly when the question is resolved
and there are no outcomes or some answer (`exists_decoder_iff`).  It is the only one exactly when every outcome is
realized or there is at most one answer (`decoder_unique_iff`).

The two directions of the criterion for a resolved question differ in strength over the constructive core.  That a
decoder leaves no outcome or some answer is excluded middle (`forall_empty_or_nonempty_iff`).  That an inhabited answer
type suffices is excluded middle together with unique choice (`forall_exists_decoder_iff`), and for one outcome and the
answers `true` and `false` it is weak excluded middle (`forall_exists_bool_decoder_iff`).  These three equivalences
are proved without axioms, as the recorded output of `#print axioms` shows; with choice both sides of each are true.
-/

set_option autoImplicit false

namespace Cascade.Observation.TotalDecoders

section Criterion
variable {M O A : Type} {Γ : Set M} {obs : M → O} {q : M → A}

theorem exists_decoder_iff :
    (∃ g : O → A, ∀ m ∈ Γ, q m = g (obs m)) ↔ Resolves Γ obs q ∧ (IsEmpty O ∨ Nonempty A) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun m hm n hn e => by rw [hg m hm, hg n hn, e], ?_⟩
    rcases isEmpty_or_nonempty O with h | ⟨⟨o⟩⟩
    exacts [.inl h, .inr ⟨g o⟩]
  · rintro ⟨h, hO | hA⟩
    · exact ⟨fun o => hO.elim o, fun m _ => hO.elim (obs m)⟩
    · exact resolves_iff_factor.1 h

theorem decoder_unique_iff {g : O → A} (hg : ∀ m ∈ Γ, q m = g (obs m)) :
    (∀ g' : O → A, (∀ m ∈ Γ, q m = g' (obs m)) → g' = g) ↔ obs '' Γ = Set.univ ∨ Subsingleton A := by
  classical
  constructor
  · intro h
    by_contra hc
    rw [not_or, Set.eq_univ_iff_forall, not_forall] at hc
    obtain ⟨⟨o, ho⟩, hA⟩ := hc
    refine hA ⟨fun a b => ?_⟩
    have key (a : A) : a = g o := by
      have := congrFun (h (Function.update g o a) fun m hm => by
        rw [Function.update_of_ne (fun e => ho ⟨m, hm, e⟩), hg m hm]) o
      rwa [Function.update_self] at this
    rw [key a, key b]
  · rintro (h | h) g' hg'
    · funext o
      obtain ⟨m, hm, rfl⟩ := h.ge (Set.mem_univ o)
      rw [← hg' m hm, hg m hm]
    · exact Subsingleton.elim _ _

end Criterion

/-! ## Logical strength -/

theorem forall_empty_or_nonempty_iff :
    (∀ (M O A : Type) (Γ : Set M) (obs : M → O) (q : M → A),
        (∃ g : O → A, ∀ m ∈ Γ, q m = g (obs m)) → (O → False) ∨ Nonempty A) ↔ ∀ Q : Prop, Q ∨ ¬ Q := by
  constructor
  · intro h Q
    rcases h Empty (PLift Q) (PLift Q) Set.univ Empty.elim Empty.elim ⟨id, fun m => m.elim⟩ with h | ⟨⟨h⟩⟩
    exacts [.inr fun hQ => h ⟨hQ⟩, .inl h.down]
  · rintro h M O A Γ obs q ⟨g, -⟩
    rcases h (Nonempty O) with ⟨⟨o⟩⟩ | h
    exacts [.inr ⟨g o⟩, .inl fun o => h ⟨o⟩]

/-- Every total functional relation between types is the graph of a function. -/
def UniqueChoice : Prop :=
  ∀ (O A : Type) (R : O → A → Prop), (∀ o, ∃ a, R o a) → (∀ o a b, R o a → R o b → a = b) →
    ∃ g : O → A, ∀ o, R o (g o)

private def value {A : Type} : (v : Option A) → (∃ a, v = some a) → {a // v = some a}
  | some a, _ => ⟨a, rfl⟩
  | none, h => False.elim (h.elim fun _ e => nomatch e)

theorem forall_exists_decoder_iff :
    (∀ (M O A : Type) (Γ : Set M) (obs : M → O) (q : M → A), Resolves Γ obs q → Nonempty A →
        ∃ g : O → A, ∀ m ∈ Γ, q m = g (obs m)) ↔ (∀ Q : Prop, Q ∨ ¬ Q) ∧ UniqueChoice := by
  constructor
  · intro h
    refine ⟨fun Q => ?_, fun O A R ht hf => ?_⟩
    · -- the answers are `true` and, if `Q` holds, `false`; the one situation exists if `Q` holds
      obtain ⟨g, hg⟩ := h (PLift Q) Unit {b : Bool // b = true ∨ Q} Set.univ (fun _ => ())
        (fun p => ⟨false, .inr p.down⟩) (fun _ _ _ _ _ => rfl) ⟨⟨true, .inl rfl⟩⟩
      match hb : g () with
      | ⟨false, hQ⟩ => exact .inl (hQ.elim (fun e => Bool.noConfusion e) id)
      | ⟨true, _⟩ =>
        exact .inr fun hQ => Bool.noConfusion (congrArg Subtype.val ((hg ⟨hQ⟩ trivial).trans hb))
    · obtain ⟨g, hg⟩ := h {p : O × A // R p.1 p.2} O (Option A) Set.univ (fun p => p.1.1)
        (fun p => some p.1.2) (fun ⟨⟨o, a⟩, ha⟩ _ ⟨⟨o', b⟩, hb⟩ _ e => by
          cases (show o = o' from e)
          exact congrArg some (hf o a b ha hb)) ⟨none⟩
      have hs (o : O) (a : A) (ha : R o a) : some a = g o := hg ⟨(o, a), ha⟩ trivial
      have hv (o : O) : ∃ a, g o = some a := (ht o).elim fun a ha => ⟨a, (hs o a ha).symm⟩
      refine ⟨fun o => (value (g o) (hv o)).1, fun o => ?_⟩
      obtain ⟨a, ha⟩ := ht o
      cases Option.some.inj ((hs o a ha).trans (value (g o) (hv o)).2)
      exact ha
  · rintro ⟨em, uc⟩ M O A Γ obs q hr ⟨a₀⟩
    obtain ⟨g, hg⟩ := uc O A
      (fun o a => (∃ m, m ∈ Γ ∧ obs m = o ∧ q m = a) ∨ (¬ ∃ m, m ∈ Γ ∧ obs m = o) ∧ a = a₀)
      (fun o => by
        rcases em (∃ m, m ∈ Γ ∧ obs m = o) with ⟨m, hm, e⟩ | h
        exacts [⟨q m, .inl ⟨m, hm, e, rfl⟩⟩, ⟨a₀, .inr ⟨h, rfl⟩⟩])
      (by
        rintro o a b (⟨m, hm, e, rfl⟩ | ⟨h, rfl⟩) (⟨n, hn, e', rfl⟩ | ⟨h', rfl⟩)
        · exact hr m hm n hn (e.trans e'.symm)
        · exact (h' ⟨m, hm, e⟩).elim
        · exact (h ⟨n, hn, e'⟩).elim
        · rfl)
    refine ⟨g, fun m hm => ?_⟩
    rcases hg (obs m) with ⟨n, hn, e, e'⟩ | ⟨h, -⟩
    exacts [(hr m hm n hn e.symm).trans e', (h ⟨m, hm, rfl⟩).elim]

theorem forall_exists_bool_decoder_iff :
    (∀ (M : Type) (Γ : Set M) (q : M → Bool), Resolves Γ (fun _ => ()) q →
        ∃ g : Unit → Bool, ∀ m ∈ Γ, q m = g ()) ↔ ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q := by
  constructor
  · intro h Q
    obtain ⟨g, hg⟩ := h (Q ⊕' ¬ Q) Set.univ (fun | .inl _ => true | .inr _ => false) (by
      rintro (a | a) - (b | b) - -
      exacts [rfl, (b a).elim, (a b).elim, rfl])
    match hb : g () with
    | true => exact .inr fun hQ => Bool.noConfusion ((hg (.inr hQ) trivial).trans hb)
    | false => exact .inl fun hQ => Bool.noConfusion ((hg (.inl hQ) trivial).trans hb)
  · intro h M Γ q hr
    rcases h (∃ m, m ∈ Γ ∧ q m = true) with h | h
    · refine ⟨fun _ => false, fun m hm => ?_⟩
      match e : q m with
      | false => rfl
      | true => exact (h ⟨m, hm, e⟩).elim
    · refine ⟨fun _ => true, fun m hm => ?_⟩
      match e : q m with
      | true => rfl
      | false => exact (h fun ⟨n, hn, e'⟩ => Bool.noConfusion (e.symm.trans ((hr m hm n hn rfl).trans e'))).elim

/-- info: 'Cascade.Observation.TotalDecoders.forall_empty_or_nonempty_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms forall_empty_or_nonempty_iff

/-- info: 'Cascade.Observation.TotalDecoders.forall_exists_decoder_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms forall_exists_decoder_iff

/-- info: 'Cascade.Observation.TotalDecoders.forall_exists_bool_decoder_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms forall_exists_bool_decoder_iff

end Cascade.Observation.TotalDecoders
