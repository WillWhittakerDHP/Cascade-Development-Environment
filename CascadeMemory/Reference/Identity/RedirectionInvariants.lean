import CascadeMemory.Reference.Identity.ProfileLanguage

/-!
# Which formulas no redirection of referents can change

Up to equivalence, the formulas without `refIs` and `coref` are the only ones whose truth value every redirection
`merge f W` keeps, over all suppliers `A` and all maps `f` that are `ProfilePreserving A W` (`merge_invariant_iff`).
The number of descriptions, the laws and the assignment of the free variables are fixed; the equivalent formula calls
no law.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerAccounts

open Cascade Cascade.Reference

/-- Only bearers below `B` are named. -/
def Below (B : ℕ) : Fml → Prop
  | .exists_ b | .refIs _ b => b < B
  | _ => True

theorem exists_below : ∀ φ : Fml, ∃ B, ∀ C ≥ B, Atomwise (Below C) φ
  | .not p => exists_below p
  | .and p q | .or p q | .allQ p q | .someQ p q =>
    let ⟨B, hB⟩ := exists_below p
    let ⟨C, hC⟩ := exists_below q
    ⟨max B C, fun D hD => ⟨hB D (le_of_max_le_left hD), hC D (le_of_max_le_right hD)⟩⟩
  | .exists_ b | .refIs _ b => ⟨b + 1, fun _ h => h⟩
  | .tt | .ff | .denotes _ | .attrIs _ _ _ | .constituent _ _ | .member _ _ | .inComponent _ _ _ | .reaches _ _ _
  | .law _ _ | .coref _ _ => ⟨0, fun _ _ => trivial⟩

theorem exists_below_laws : ∀ L : List Law, ∃ B, ∀ C ≥ B, ∀ lw ∈ L, Atomwise (Below C) lw.body
  | [] => ⟨0, by simp⟩
  | lw :: L =>
    let ⟨B, hB⟩ := exists_below lw.body
    let ⟨C, hC⟩ := exists_below_laws L
    ⟨max B C, fun D hD => List.forall_mem_cons.2 ⟨hB D (le_of_max_le_left hD), hC D (le_of_max_le_right hD)⟩⟩

/-- Different descriptions have different referents, none of them below `B`. -/
def Apart (B : ℕ) (W : World) : Prop :=
  (∀ d b, W.ref d = some b → B ≤ b) ∧ ∀ d e, corefA W d e → d = e

theorem exists_refEqFree (n B : ℕ) : ∀ (L : List Law) (env : List ℕ) (φ : Fml),
    (∀ lw ∈ L, Atomwise (Below B) lw.body) → Atomwise (Below B) φ →
      ∃ ψ, (RefEqFree ψ ∧ Atomwise (Below B) ψ) ∧
        ∀ A W, Apart B W → (fsemA A n W L env φ ↔ fsemA A n W [] [] ψ)
  | L, env, .tt, _, _ => ⟨.tt, ⟨trivial, trivial⟩, by simp [fsemA]⟩
  | L, env, .ff, _, _ => ⟨.ff, ⟨trivial, trivial⟩, by simp [fsemA]⟩
  | L, env, .not p, hL, h => by
    obtain ⟨p', h1, h2⟩ := exists_refEqFree n B L env p hL h
    exact ⟨.not p', h1, fun A W hW => by rw [fsemA, fsemA, h2 A W hW]⟩
  | L, env, .and p q, hL, h => by
    obtain ⟨p', h1, h2⟩ := exists_refEqFree n B L env p hL h.1
    obtain ⟨q', h3, h4⟩ := exists_refEqFree n B L env q hL h.2
    exact ⟨.and p' q', ⟨⟨h1.1, h3.1⟩, h1.2, h3.2⟩, fun A W hW => by rw [fsemA, fsemA, h2 A W hW, h4 A W hW]⟩
  | L, env, .or p q, hL, h => by
    obtain ⟨p', h1, h2⟩ := exists_refEqFree n B L env p hL h.1
    obtain ⟨q', h3, h4⟩ := exists_refEqFree n B L env q hL h.2
    exact ⟨.or p' q', ⟨⟨h1.1, h3.1⟩, h1.2, h3.2⟩, fun A W hW => by rw [fsemA, fsemA, h2 A W hW, h4 A W hW]⟩
  | L, env, .denotes t, _, _ => ⟨.denotes (.d (t.eval env)), ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .exists_ b, _, h => ⟨.exists_ b, ⟨trivial, h⟩, by simp [fsemA]⟩
  | L, env, .refIs t b, _, h => ⟨.ff, ⟨trivial, trivial⟩, fun A W hW => by
      simp only [fsemA, iff_false]; exact fun hb => (hW.1 _ _ hb).not_gt h⟩
  | L, env, .coref t u, _, _ => by
    by_cases h : t.eval env = u.eval env
    · exact ⟨.denotes (.d (t.eval env)), ⟨trivial, trivial⟩, fun A W _ => by
        rw [fsemA_coref_iff, ← h, corefA_refl_iff, fsemA]; rfl⟩
    · exact ⟨.ff, ⟨trivial, trivial⟩, fun A W hW => by
        rw [fsemA_coref_iff, fsemA, iff_false]; exact fun hc => h (hW.2 _ _ hc)⟩
  | L, env, .attrIs a t v, _, _ => ⟨.attrIs a (.d (t.eval env)) v, ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .constituent X t, _, _ => ⟨.constituent X (.d (t.eval env)), ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .member X t, _, _ => ⟨.member X (.d (t.eval env)), ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .inComponent X c t, _, _ =>
    ⟨.inComponent X c (.d (t.eval env)), ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .reaches t Y l, _, _ => ⟨.reaches (.d (t.eval env)) Y l, ⟨trivial, trivial⟩, by simp [fsemA, Tm.eval]⟩
  | L, env, .law i args, hL, _ => by
    cases h : L[i]? with
    | none => exact ⟨.ff, ⟨trivial, trivial⟩, fun A W _ => by rw [fsemA, fsemA]; split <;> simp_all⟩
    | some lw =>
      have := (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨ψ, h1, h2⟩ := exists_refEqFree n B (L.take i) (args.map (Tm.eval env)) lw.body
        (fun l hl => hL l (List.mem_of_mem_take hl)) (hL lw (List.mem_of_getElem? h))
      exact ⟨ψ, h1, fun A W hW => by rw [← h2 A W hW, fsemA]; split <;> simp_all⟩
  | L, env, .allQ κ p, hL, h => by
    choose κ' h1 h2 using fun x => exists_refEqFree n B L (x :: env) κ hL h.1
    choose p' h3 h4 using fun x => exists_refEqFree n B L (x :: env) p hL h.2
    obtain ⟨ψ, h5, h6⟩ := conj n (fun x => .or (.not (κ' x)) (p' x)) fun x => ⟨⟨(h1 x).1, (h3 x).1⟩, (h1 x).2, (h3 x).2⟩
    refine ⟨ψ, h5, fun A W hW => ?_⟩
    rw [h6, fsemA]
    exact forall₂_congr fun x _ => by rw [h2 x A W hW, h4 x A W hW, fsemA, fsemA, imp_iff_not_or]
  | L, env, .someQ κ p, hL, h => by
    choose κ' h1 h2 using fun x => exists_refEqFree n B L (x :: env) κ hL h.1
    choose p' h3 h4 using fun x => exists_refEqFree n B L (x :: env) p hL h.2
    obtain ⟨ψ, h5, h6⟩ := conj n (fun x => .not (.and (κ' x) (p' x)))
      fun x => ⟨⟨(h1 x).1, (h3 x).1⟩, (h1 x).2, (h3 x).2⟩
    refine ⟨.not ψ, h5, fun A W hW => ?_⟩
    rw [fsemA, h6, fsemA]
    simp only [h2 _ A W hW, h4 _ A W hW, fsemA, not_forall, not_not, exists_prop]
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)
where
  conj (m : ℕ) (g : ℕ → Fml) (hg : ∀ x, RefEqFree (g x) ∧ Atomwise (Below B) (g x)) :
      ∃ ψ, (RefEqFree ψ ∧ Atomwise (Below B) ψ) ∧
        ∀ A W, fsemA A n W [] [] ψ ↔ ∀ x < m, fsemA A n W [] [] (g x) := by
    induction m with
    | zero => exact ⟨.tt, ⟨trivial, trivial⟩, by simp [fsemA]⟩
    | succ m ih =>
      obtain ⟨ψ, h1, h2⟩ := ih
      exact ⟨.and ψ (g m), ⟨⟨h1.1, (hg m).1⟩, h1.2, (hg m).2⟩, fun A W => by
        rw [fsemA, h2, Nat.forall_lt_succ_right]⟩

theorem merge_invariant_iff (n : ℕ) (L : List Law) (env : List ℕ) (φ : Fml) :
    (∀ A W f, ProfilePreserving A W f → (fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ)) ↔
      ∃ ψ, RefEqFree ψ ∧ ∀ A W, fsemA A n W L env φ ↔ fsemA A n W [] [] ψ := by
  refine ⟨fun H => ?_, fun ⟨ψ, hψ, h⟩ A W f hf => by rw [h, h, merge_invariant hf n [] ψ [] hψ]⟩
  obtain ⟨B₁, h₁⟩ := exists_below φ
  obtain ⟨B₂, h₂⟩ := exists_below_laws L
  obtain ⟨B, hφ, hL⟩ : ∃ B, Atomwise (Below B) φ ∧ ∀ lw ∈ L, Atomwise (Below B) lw.body :=
    ⟨max B₁ B₂, h₁ _ (le_max_left _ _), h₂ _ (le_max_right _ _)⟩
  obtain ⟨ψ, ⟨hψ, hψB⟩, hiff⟩ := exists_refEqFree n B L env φ hL hφ
  refine ⟨ψ, hψ, fun A W => ?_⟩
  -- Bearers from `B` on move to even tokens; the odd ones give each description a token with its referent's profile.
  let σ : ℕ → ℕ := fun b => if b < B then b else 2 * b
  let ρ : ℕ → ℕ := fun t => if t < B then t else if t % 2 = 0 then t / 2 else (W.ref (t / 2 - B)).getD 0
  have hρσ : ∀ b, ρ (σ b) = b := fun b => by
    simp only [ρ, σ]; split_ifs <;> omega
  have hρτ : ∀ d b, W.ref d = some b → ρ (2 * (B + d) + 1) = b := fun d b h => by
    simp only [ρ, show ¬ 2 * (B + d) + 1 < B by omega, show ¬ (2 * (B + d) + 1) % 2 = 0 by omega, if_false,
      show (2 * (B + d) + 1) / 2 - B = d by omega, h, Option.getD_some]
  let A₁ : Atoms := ⟨fun X t => A.constituent X (ρ t), fun X t => A.member X (ρ t),
    fun X c t => A.inComponent X c (ρ t), fun t => A.reaches (ρ t)⟩
  let W₁ : World := ⟨fun d => (W.ref d).map fun _ => 2 * (B + d) + 1, fun t => W.ex (ρ t), fun a t => W.val a (ρ t)⟩
  have hf : ProfilePreserving A₁ W₁ (σ ∘ ρ) := by constructor <;> intros <;> simp [A₁, W₁, hρσ]
  have hsep : Apart B W₁ := by
    refine ⟨fun d b h => ?_, fun d e ⟨b, h, h'⟩ => ?_⟩ <;> simp only [W₁, Option.map_eq_some_iff] at *
    · obtain ⟨_, -, rfl⟩ := h; omega
    · obtain ⟨_, -, rfl⟩ := h; obtain ⟨_, -, h'⟩ := h'; omega
  have href : ∀ d, (merge (σ ∘ ρ) W₁).ref d = (W.ref d).map σ := fun d => by
    cases h : W.ref d <;> simp [merge, W₁, h, hρτ d]
  have hinj : Function.Injective σ := Function.LeftInverse.injective hρσ
  have key : ∀ L env φ, (∀ lw ∈ L, Atomwise (Below B) lw.body) → Atomwise (Below B) φ →
      (fsemA A₁ n (merge (σ ∘ ρ) W₁) L env φ ↔ fsemA A n W L env φ) := by
    refine fun L env φ hL h => fsemA_congr (P := Below B) (fun d => ?_) (fun b hb => ?_) (fun t b hb d => ?_)
      (fun t u _ d e => ?_) L env φ (fun _ _ _ => hL) h
    · rw [href, Option.map_map]
      exact congrArg (Option.map · _) (funext fun b => by simp [profile, A₁, W₁, merge, hρσ])
    · exact congrArg W.ex (if_pos hb)
    · have : σ b = b := if_pos hb
      rw [href]; exact (Option.map_injective hinj).eq_iff' (by simp [this])
    · simp only [corefA, href]
      cases W.ref d <;> cases W.ref e <;> simp [hinj.eq_iff]
  rw [← key L env φ hL hφ, H A₁ W₁ _ hf, hiff A₁ W₁ hsep, ← merge_invariant hf n [] ψ [] hψ,
    key [] [] ψ (by simp) hψB]

end Cascade.Reference.Identity.BearerAccounts
