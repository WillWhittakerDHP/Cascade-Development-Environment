import CascadeMemory.Inquiry.Revision.Justification

/-!
# Suppliers that rest on other suppliers

For an active set closed under resting, withdrawal leaves the greatest set of active entries that avoids what is
withdrawn and is closed under resting (`Inquiry.withdraw_isGreatest`), and it is the withdrawal of own assertions in a
structure of justifications, cycles of resting included (`Inquiry.justified_fam`).

Two inquiries with the same base, contents and active entries, one entry borrowing an identification from the other in
the first only, have the same family, and give different answers once the lender is withdrawn
(`BorrowedIdentification.borrowed_vs_independent`).

When suppliers of meanings do not rest on one another, `R s m μ` saying that `s` supplied the meaning `μ` in the case
`m`, two such relations give the same expanded family after every withdrawal of suppliers exactly when they agree on
the cases of the family (`expand_withdraw_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Cascade.Answer

variable {M Tok : Type}

theorem Inquiry.withdraw_isGreatest (I : Inquiry M Tok) (hI : ∀ t ∈ I.active, ∀ s, I.rests t s → s ∈ I.active)
    (W : Set Tok) :
    IsGreatest {D | D ⊆ I.active \ W ∧ ∀ t ∈ D, ∀ s, I.rests t s → s ∈ D} (I.withdraw W).active := by
  refine ⟨⟨fun t ht => ⟨ht.1, fun hw => ht.2 t hw .refl⟩, fun t ht s hs =>
    ⟨hI t ht.1 s hs, fun u hu hd => ht.2 u hu (.head hs hd)⟩⟩, ?_⟩
  rintro D ⟨hD, hc⟩ t ht
  have hr {s : Tok} (hd : I.Depends t s) : s ∈ D := by
    induction hd with
    | refl => exact ht
    | tail _ hr ih => exact hc _ ih _ hr
  exact ⟨(hD ht).1, fun s hs hd => (hD (hr hd)).2 hs⟩

namespace BorrowedIdentification

/-- A case: whether `P` failed, whether `Q` failed, and which of them the word "backup" designates (`true` for `P`).
The records say that `P` failed and `Q` did not.  Entry `0` says that "backup" designates `P`; entry `1` that the backup
failed.  With `borrowed`, entry `1` takes its use of the word from entry `0`. -/
def testimony (borrowed : Bool) : Inquiry (Bool × Bool × Bool) (Fin 2) :=
  ⟨{m | m.1 = true ∧ m.2.1 = false}, ![fun m => m.2.2 = true, fun m => (if m.2.2 then m.1 else m.2.1) = true],
    fun t s => borrowed = true ∧ t = 1 ∧ s = 0, Set.univ⟩

/-- Did the backup pass? -/
def passed (m : Bool × Bool × Bool) : Bool := !(if m.2.2 then m.1 else m.2.1)

theorem depends_iff (b : Bool) (t s : Fin 2) :
    (testimony b).Depends t s ↔ t = s ∨ (b = true ∧ t = 1 ∧ s = 0) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hr ih => obtain ⟨hb, rfl, rfl⟩ := hr; rcases ih with rfl | ⟨-, -, h⟩ <;> simp_all
  · rintro (rfl | h)
    · exact .refl
    · exact .single h

theorem borrowed_vs_independent :
    (testimony true).fam = (testimony false).fam ∧ Field (testimony true).fam passed = {false} ∧
      Field ((testimony false).withdraw {0}).fam passed = {false} ∧
      Field ((testimony true).withdraw {0}).fam passed = Set.univ := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext a <;>
    simp only [Cascade.Answer.Field, Set.mem_image, Inquiry.fam, Cascade.Support.fam, Inquiry.withdraw, depends_iff] <;>
    cases a <;> simp [testimony, passed, Fin.forall_fin_two]

end BorrowedIdentification

theorem expand_withdraw_iff {S X : Type} (Γ : Set M) (R R' : S → M → X → Prop) :
    (∀ W : Set S, Cascade.Family.expand Γ (fun m => {μ | ∃ s ∉ W, R s m μ}) =
      Cascade.Family.expand Γ fun m => {μ | ∃ s ∉ W, R' s m μ}) ↔ ∀ m ∈ Γ, ∀ s μ, R s m μ ↔ R' s m μ := by
  constructor
  · intro h m hm s μ
    have := Set.ext_iff.1 (h {s}ᶜ) (m, μ)
    simpa [Cascade.Family.expand, hm] using this
  · intro h W
    ext ⟨m, μ⟩
    simp only [Cascade.Family.expand, Set.mem_ofPred_eq]
    exact and_congr_right fun hm => exists_congr fun s => and_congr_right fun _ => h m hm s μ

/-- Every entry `t` becomes a node `inl t` with one justification: the own assertions `inr s` of all the entries `s`
that `t` depends on, `t` among them. -/
def Inquiry.justified (I : Inquiry M Tok) : Justification.JInquiry M (Tok ⊕ Tok) where
  base := I.base
  content := Sum.elim I.content fun _ _ => True
  just := Sum.elim (fun t => {.inr '' {s | I.Depends t s}}) fun _ => ∅

theorem Inquiry.in_justified_iff (I : Inquiry M Tok) (D : Set Tok) (t : Tok) :
    Justification.In I.justified (.inr '' D) (.inl t) ↔ ∀ s, I.Depends t s → s ∈ D := by
  constructor
  · rintro (h | ⟨hA, hall⟩) s hs
    · simp at h
    · obtain rfl := hA
      cases hall (.inr s) ⟨s, hs, rfl⟩ with
      | asserted h => simpa using h
      | derived h => exact h.elim
  · exact fun h => .derived rfl (by rintro _ ⟨s, hs, rfl⟩; exact .asserted ⟨s, h s hs, rfl⟩)

theorem Inquiry.justified_fam (I : Inquiry M Tok)
    (hI : ∀ t ∈ I.active, ∀ s, I.rests t s → s ∈ I.active) (W : Set Tok) :
    Justification.fam I.justified (.inr '' I.active \ .inr '' W) = (I.withdraw W).fam := by
  have hc {t s : Tok} (ht : t ∈ I.active) (h : I.Depends t s) : s ∈ I.active := by
    induction h with
    | refl => exact ht
    | tail _ hr ih => exact hI _ ih _ hr
  have key (t : Tok) : (∀ s, I.Depends t s → s ∈ I.active \ W) ↔ t ∈ (I.withdraw W).active :=
    ⟨fun h => ⟨(h t .refl).1, fun s hs hd => (h s hd).2 hs⟩, fun h s hd => ⟨hc h.1 hd, fun hs => h.2 s hs hd⟩⟩
  rw [← Set.image_diff Sum.inr_injective]
  ext m
  simp only [Justification.fam, Inquiry.fam, Cascade.Support.fam, Set.mem_ofPred_eq, Sum.forall,
    I.in_justified_iff, key]
  simp [Inquiry.justified, Inquiry.withdraw]

end Cascade.Inquiry.Revision
