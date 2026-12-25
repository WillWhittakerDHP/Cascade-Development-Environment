import Cascade.Language.Polarity
import Cascade.Language.Reference

/-!
# What translated formulas can see of an interpretation

Let `J` be an interpretation of the reference signature with the domains and constants of a reference interpretation.
No translated formula tells the two apart iff they agree on which description refers to which bearer, on which bearers
exist, and on every other relation at the bearers some description refers to (`sat_translate_iff_iff`).  This holds for
each law list.  In particular attributes of bearers no description refers to are invisible, also when `J` gives such
an attribute both values or none (`sat_translate_iff_of_attr`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Locality.TranslatedFormulas
open Cascade.Language Cascade.Language.Referential

variable {A : Atoms} {W : World} {N : ℕ} {J : Interp refSig RefElem}

theorem sat_rel_of_eval {E : Type} {I : Interp refSig E} {ρ : Assign E} {r : RefRel} {ts : List Term} {es : List E}
    (h : Term.evalList I ρ ts = some es) : sat I ρ (.rel r ts) ↔ I.holds r es :=
  ⟨fun ⟨_, h', hr⟩ => Option.some.inj (h.symm.trans h') ▸ hr, fun hr => ⟨es, h, hr⟩⟩

theorem sat_tr_iff (hdom : J.dom = (refInterp A W N).dom) (hconst : J.const = (refInterp A W N).const)
    (href : ∀ d b, J.holds .ref [.desc d, .bearer b] ↔ W.ref d = some b)
    (hex : ∀ b, J.holds .exists_ [.bearer b] ↔ W.ex b = true)
    (hrel : ∀ r ≠ RefRel.ref, ∀ d b, W.ref d = some b → (J.holds r [.bearer b] ↔ refHolds A W r [.bearer b]))
    (L : List Law) (n : ℕ) (s : List Term) (φ : Fml) (env : List ℕ) (ρ : Assign RefElem) (hG : Good A W N n s env ρ) :
    sat J ρ (tr L n s φ) ↔ sat (refInterp A W N) ρ (tr L n s φ) := by
  have exs (ρ : Assign RefElem) (n : ℕ) (k : RefSort) (φ : Formula refSig) (h : ∀ e ∈ refDom N k,
      (sat J (Function.update ρ n (some e)) φ ↔ sat (refInterp A W N) (Function.update ρ n (some e)) φ)) :
      sat J ρ (.ex n k φ) ↔ sat (refInterp A W N) ρ (.ex n k φ) := by
    change (∃ e ∈ J.dom k, _) ↔ ∃ e ∈ (refInterp A W N).dom k, _
    rw [hdom]; exact exists_congr fun e => and_congr_right (h e)
  have ref {ρ' : Assign RefElem} {t u : Term} {d b : ℕ} (ht : t.eval (refInterp A W N) ρ' = some (.desc d))
      (hu : u.eval (refInterp A W N) ρ' = some (.bearer b)) :
      (sat J ρ' (.rel .ref [t, u]) ↔ W.ref d = some b) ∧
        (sat (refInterp A W N) ρ' (.rel .ref [t, u]) ↔ W.ref d = some b) := by
    have h : Term.evalList (refInterp A W N) ρ' [t, u] = some [.desc d, .bearer b] := by simp [Term.evalList, ht, hu]
    exact ⟨(sat_rel_of_eval ((evalList_congr hconst _ _).trans h)).trans (href d b), sat_rel_of_eval h⟩
  have var {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem} (hG : Good A W N n s env ρ) (t : Tm) (b : ℕ) :=
    ref (eval_trTm hG (good_agree hG (.bearer b) _ fun _ _ => rfl) t) (eval_var_update ρ n (.bearer b))
  have at_ {n : ℕ} {s : List Term} {env : List ℕ} {ρ : Assign RefElem} (hG : Good A W N n s env ρ) (t : Tm)
      {r : RefRel} (hr : r ≠ .ref) :
      sat J ρ (ofBearer n (trTm s t) r) ↔ sat (refInterp A W N) ρ (ofBearer n (trTm s t) r) := by
    refine exs _ _ _ _ ?_
    rintro _ ⟨b, rfl⟩
    refine (and_congr_left' (var hG t b).1).trans (Iff.trans (and_congr_right fun hb => ?_)
      (and_congr_left' (var hG t b).2).symm)
    have h : Term.evalList (refInterp A W N) (Function.update ρ n (some (.bearer b))) [.var n] = some [.bearer b] := by
      simp [Term.evalList, Term.eval]
    exact (sat_rel_of_eval ((evalList_congr hconst _ _).trans h)).trans
      ((hrel r hr _ b hb).trans (sat_rel_of_eval h).symm)
  induction hm : L.length using Nat.strong_induction_on generalizing L n s φ env ρ with
  | _ m IH =>
  subst hm
  induction φ generalizing n s env ρ with
  | tt | ff => rw [tr]; rfl
  | not p ih => rw [tr]; exact not_congr (ih n s env ρ hG)
  | and p q ihp ihq => rw [tr]; exact and_congr (ihp n s env ρ hG) (ihq n s env ρ hG)
  | or p q ihp ihq => rw [tr]; exact or_congr (ihp n s env ρ hG) (ihq n s env ρ hG)
  | denotes t =>
    rw [tr]
    refine exs _ _ _ _ ?_
    rintro _ ⟨b, rfl⟩
    exact (var hG t b).1.trans (var hG t b).2.symm
  | exists_ b =>
    rw [tr]
    have h : Term.evalList (refInterp A W N) ρ [.const (bearerConst b)] = some [.bearer b] := by
      simp [Term.evalList, eval_bearerConst]
    exact (sat_rel_of_eval ((evalList_congr hconst _ _).trans h)).trans
      ((hex b).trans (sat_rel_of_eval (r := .exists_) h).symm)
  | refIs t b =>
    rw [tr]
    have h := ref (eval_trTm hG (fun _ _ => rfl) t) (eval_bearerConst ρ b)
    exact h.1.trans h.2.symm
  | coref t u =>
    rw [tr]
    refine exs _ _ _ _ ?_
    rintro _ ⟨b, rfl⟩
    exact and_congr ((var hG t b).1.trans (var hG t b).2.symm) ((var hG u b).1.trans (var hG u b).2.symm)
  | attrIs a t v => rw [tr]; exact at_ hG t (by simp)
  | constituent X t => rw [tr]; exact at_ hG t (by simp)
  | member X t => rw [tr]; exact at_ hG t (by simp)
  | inComponent X c t => rw [tr]; exact at_ hG t (by simp)
  | reaches t Y l => rw [tr]; exact at_ hG t (by simp)
  | law i args =>
    rw [tr]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact IH _ (by simp only [List.length_take]; omega) (L.take i) n _ lw.body _ ρ (good_args hG args) rfl
    · rfl
  | allQ κ p ihκ ihp =>
    rw [tr]
    change (∀ e ∈ J.dom .desc, _) ↔ ∀ e ∈ (refInterp A W N).dom .desc, _
    rw [hdom]
    refine forall_congr' fun e => imp_congr_right ?_
    rintro ⟨x, -, rfl⟩
    exact or_congr (not_congr (ihκ _ _ _ _ (good_succ hG x))) (ihp _ _ _ _ (good_succ hG x))
  | someQ κ p ihκ ihp =>
    rw [tr]
    refine exs _ _ _ _ ?_
    rintro _ ⟨x, -, rfl⟩
    exact and_congr (ihκ _ _ _ _ (good_succ hG x)) (ihp _ _ _ _ (good_succ hG x))

theorem sat_translate_iff_iff (hdom : J.dom = (refInterp A W N).dom) (hconst : J.const = (refInterp A W N).const)
    (L : List Law) :
    (∀ φ, sat J Assign.empty (Referential.translate L φ) ↔
        sat (refInterp A W N) Assign.empty (Referential.translate L φ)) ↔
      (∀ d b, J.holds .ref [.desc d, .bearer b] ↔ W.ref d = some b) ∧
      (∀ b, J.holds .exists_ [.bearer b] ↔ W.ex b = true) ∧
      ∀ r ≠ RefRel.ref, ∀ d b, W.ref d = some b → (J.holds r [.bearer b] ↔ refHolds A W r [.bearer b]) := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ φ => sat_tr_iff hdom hconst h₁ h₂ h₃ L 0 [] φ [] _ (good_empty _)⟩
  have href (d b : ℕ) : J.holds .ref [.desc d, .bearer b] ↔ W.ref d = some b := by
    have h := h (.refIs (.d d) b)
    have e : Term.evalList (refInterp A W N) Assign.empty [trTm [] (.d d), .const (bearerConst b)] =
        some [.desc d, .bearer b] := by simp [Term.evalList, trTm, eval_descConst, eval_bearerConst]
    rw [Referential.translate, tr] at h
    exact (sat_rel_of_eval ((evalList_congr hconst _ _).trans e)).symm.trans (h.trans (sat_rel_of_eval e))
  have hex (b : ℕ) : J.holds .exists_ [.bearer b] ↔ W.ex b = true := by
    have h := h (.exists_ b)
    have e : Term.evalList (refInterp A W N) Assign.empty [.const (bearerConst b)] = some [.bearer b] := by
      simp [Term.evalList, eval_bearerConst]
    rw [Referential.translate, tr] at h
    exact (sat_rel_of_eval ((evalList_congr hconst _ _).trans e)).symm.trans (h.trans (sat_rel_of_eval e))
  refine ⟨href, hex, fun r hr d b hb => ?_⟩
  have key (φ : Fml) (hφ : Referential.translate L φ = ofBearer 0 (.const (descConst d)) r) :
      J.holds r [.bearer b] ↔ refHolds A W r [.bearer b] := by
    have one (I : Interp refSig RefElem) (hI : I.dom = (refInterp A W N).dom) (hc : I.const = (refInterp A W N).const)
        (hR : ∀ d b, I.holds .ref [.desc d, .bearer b] ↔ W.ref d = some b) :
        sat I Assign.empty (ofBearer 0 (.const (descConst d)) r) ↔ I.holds r [.bearer b] := by
      have e (c : ℕ) : Term.evalList I (Function.update Assign.empty 0 (some (.bearer c)))
          [.const (descConst d), .var 0] = some [.desc d, .bearer c] := by
        simp [Term.evalList, Term.eval, hc, refInterp, descConst]
      have e' (c : ℕ) : Term.evalList I (Function.update Assign.empty 0 (some (.bearer c))) [.var 0] =
          some [.bearer c] := by simp [Term.evalList, Term.eval]
      constructor
      · rintro ⟨_, hx, h₁, h₂⟩
        obtain ⟨c, rfl⟩ : _ ∈ (refInterp A W N).dom .bearer := hI ▸ hx
        obtain rfl : b = c := Option.some.inj (hb.symm.trans ((hR d c).1 ((sat_rel_of_eval (e c)).1 h₁)))
        exact (sat_rel_of_eval (e' b)).1 h₂
      · exact fun h => ⟨.bearer b, hI ▸ ⟨b, rfl⟩, (sat_rel_of_eval (e b)).2 ((hR d b).2 hb),
          (sat_rel_of_eval (e' b)).2 h⟩
    have h := h φ
    rw [hφ] at h
    exact (one J hdom hconst href).symm.trans (h.trans (one _ rfl rfl fun _ _ => Iff.rfl))
  cases r with
  | ref => exact absurd rfl hr
  | exists_ => exact hex b
  | attr a v => exact key (.attrIs a (.d d) v) (by rw [Referential.translate, tr]; rfl)
  | constituent X => exact key (.constituent X (.d d)) (by rw [Referential.translate, tr]; rfl)
  | member X => exact key (.member X (.d d)) (by rw [Referential.translate, tr]; rfl)
  | inComponent X c => exact key (.inComponent X c (.d d)) (by rw [Referential.translate, tr]; rfl)
  | reaches Y l => exact key (.reaches (.d d) Y l) (by rw [Referential.translate, tr]; rfl)

theorem sat_translate_iff_of_attr (hdom : J.dom = (refInterp A W N).dom) (hconst : J.const = (refInterp A W N).const)
    (h : ∀ (r : RefRel) (es : List RefElem),
      (∀ a v b, r = .attr a v → es = [.bearer b] → ∃ d, W.ref d = some b) →
        (J.holds r es ↔ (refInterp A W N).holds r es))
    (L : List Law) (φ : Fml) :
    sat J Assign.empty (Referential.translate L φ) ↔
      sat (refInterp A W N) Assign.empty (Referential.translate L φ) := by
  refine (sat_translate_iff_iff hdom hconst L).2 ⟨fun d b => h _ _ (by simp), fun b => h _ _ (by simp),
    fun r _ d b hb => h _ _ ?_⟩ φ
  rintro _ _ c - hc
  obtain rfl : b = c := by simpa using hc
  exact ⟨d, hb⟩

end Cascade.Reference.Locality.TranslatedFormulas
