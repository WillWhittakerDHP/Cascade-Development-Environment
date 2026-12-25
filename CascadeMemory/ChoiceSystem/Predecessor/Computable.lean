import CascadeMemory.ChoiceSystem.Predecessor.Basic
import Mathlib.Computability.RE

/-!
# Computably presented choice systems

Certificate schemes for viability, and the difficulty of the existence of an infinite run.  A set is
the set of verdicts certified by a scheme exactly when it is recursively enumerable and its verdicts
are true.  With infinite branching allowed, the existence of an infinite run is a `Σ¹₁` condition and
every `Σ¹₁` set reduces to it.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

/-- A family of choice systems with states and choices coded by naturals, whose admittedness,
enabledness and response membership are decidable uniformly in the system. -/
structure ComputablyPresented (M : ℕ → ChoiceSys ℕ ℕ) : Prop where
  adm : ComputablePred fun a : ℕ × ℕ => a.2 ∈ (M a.1).adm
  en : ComputablePred fun a : (ℕ × ℕ) × ℕ => (M a.1.1).en a.1.2 a.2
  resp : ComputablePred fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 ∈ (M a.1.1.1).resp a.1.1.2 a.1.2

/-- A certificate scheme for viability: a decidable check of a witness `w` for a verdict on a system
and a start (`true` for viable), sound for both verdicts. -/
structure CertificateScheme (M : ℕ → ChoiceSys ℕ ℕ) where
  Check : (ℕ × ℕ) × Bool → ℕ → Prop
  computable : ComputablePred fun a : ((ℕ × ℕ) × Bool) × ℕ => Check a.1 a.2
  sound : ∀ e s v w, Check ((e, s), v) w → (v = true ↔ s ∈ V (M e))

theorem rePred_iff_exists_computablePred {α : Type} [Primcodable α] {p : α → Prop} :
    REPred p ↔ ∃ Q : α → ℕ → Prop, ComputablePred (fun a : α × ℕ => Q a.1 a.2) ∧
      ∀ a, p a ↔ ∃ w, Q a w := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h
    refine ⟨fun a w => (Nat.Partrec.Code.evaln w c (Encodable.encode a)).isSome, ?_, fun a => ?_⟩
    · refine Computable.computablePred ?_
      simpa using (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (.const c)).pair (Primrec.encode.comp .fst)))).to_comp
    · have : p a ↔ (c.eval (Encodable.encode a)).Dom := by simp [hc, Part.assert]
      simp only [this, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
      exact exists_comm
  · rintro ⟨Q, hQ, h⟩
    have : Partrec fun a => Nat.rfind fun n => Part.some (decide (Q a n)) :=
      Partrec.rfind hQ.decide.partrec
    exact this.dom_re.of_eq fun a => (Nat.rfind_dom (p := fun n => Part.some (decide (Q a n)))).trans
      (by simp [h])

theorem certified_iff_rePred (M : ℕ → ChoiceSys ℕ ℕ) (A : (ℕ × ℕ) × Bool → Prop) :
    (∃ K : CertificateScheme M, ∀ x, A x ↔ ∃ w, K.Check x w) ↔
      REPred A ∧ ∀ e s v, A ((e, s), v) → (v = true ↔ s ∈ V (M e)) := by
  rw [rePred_iff_exists_computablePred]
  constructor
  · rintro ⟨K, h⟩
    exact ⟨⟨K.Check, K.computable, h⟩, fun e s v ha => ((h _).1 ha).elim (K.sound e s v)⟩
  · rintro ⟨⟨Q, hQ, h⟩, hs⟩
    exact ⟨⟨Q, hQ, fun e s v w hw => hs e s v ((h _).2 ⟨w, hw⟩)⟩, h⟩

/-- An infinite admitted run from `s`, along enabled choices. -/
def HasRun {S C : Type} (M : ChoiceSys S C) (s : S) : Prop :=
  ∃ r : ℕ → S, r 0 = s ∧ ∀ n, r n ∈ M.adm ∧ ∃ c, M.en (r n) c ∧ r (n + 1) ∈ M.resp (r n) c

/-- `Σ¹₁` sets of naturals, in normal form: some function has all its finite restrictions accepted by
a decidable test. -/
def Sigma11 (A : ℕ → Prop) : Prop :=
  ∃ R : ℕ × List ℕ → Prop, ComputablePred R ∧
    ∀ x, A x ↔ ∃ f : ℕ → ℕ, ∀ n, R (x, (List.range n).map f)

theorem Sigma11.exists_hasRun {A : ℕ → Prop} (h : Sigma11 A) :
    ∃ M, ComputablyPresented M ∧ ∀ x, A x ↔ HasRun (M x) 0 := by
  classical
  obtain ⟨R, hR, hA⟩ := h
  let d : ℕ → List ℕ := Denumerable.ofNat (List ℕ)
  have hd : Computable d := Computable.ofNat _
  refine ⟨fun x => ⟨{s | R (x, d s)}, fun _ _ => True,
    fun s c => {t | t = Encodable.encode (d s ++ [c])}⟩, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · exact Computable.computablePred
      (hR.decide.comp (Computable.fst.pair (hd.comp Computable.snd)))
  · exact Computable.computablePred (by simpa using Computable.const true)
  · refine Computable.computablePred ?_
    have h : Computable fun a : ((ℕ × ℕ) × ℕ) × ℕ => Encodable.encode (d a.1.1.2 ++ [a.1.2]) :=
      Computable.encode.comp (Computable.list_concat.comp
        (hd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst))
    exact (Primrec.eq (α := ℕ)).decide.to_comp.comp Computable.snd h
  · rw [hA]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun n => Encodable.encode ((List.range n).map f), rfl, fun n => ⟨?_, f n, trivial, ?_⟩⟩
      · simpa [d] using hf n
      · simp [d, List.range_succ]
    · rintro ⟨r, h0, hr⟩
      choose ha f _ hs using hr
      have key : ∀ n, d (r n) = (List.range n).map f := fun n => by
        induction n with
        | zero => rw [h0]; exact Denumerable.ofNat_encode ([] : List ℕ)
        | succ n ih => rw [show r (n + 1) = _ from hs n]; simp [d, List.range_succ, ← ih]
      exact ⟨f, fun n => key n ▸ ha n⟩

theorem ComputablyPresented.sigma11_hasRun {M : ℕ → ChoiceSys ℕ ℕ} (h : ComputablyPresented M)
    {e s : ℕ → ℕ} (he : Computable e) (hs : Computable s) :
    Sigma11 fun x => HasRun (M (e x)) (s x) := by
  classical
  have hget : ∀ k, Computable fun a : ℕ × List ℕ => (a.2.getD (a.2.length - k) 0).unpair :=
    fun k => (Primrec.unpair.comp ((Primrec.list_getD 0).comp .snd
      (Primrec.nat_sub.comp (Primrec.list_length.comp .snd) (.const k)))).to_comp
  let q := fun a : ℕ × List ℕ => (a.2.getD (a.2.length - 2) 0).unpair
  let q' := fun a : ℕ × List ℕ => (a.2.getD (a.2.length - 1) 0).unpair
  have hq : Computable q := hget 2
  have hq' : Computable q' := hget 1
  have hex : Computable fun a : ℕ × List ℕ => e a.1 := he.comp .fst
  have hq1 := Computable.fst.comp hq
  have hq2 := Computable.snd.comp hq
  have hand := Primrec.and.to_comp
  have hor := Primrec.or.to_comp
  have hlen : Computable fun a : ℕ × List ℕ => a.2.length := Computable.list_length.comp .snd
  refine ⟨fun a => a.2.length < 2 ∨ ((a.2.length ≠ 2 ∨ (q a).1 = s a.1) ∧
    (q a).1 ∈ (M (e a.1)).adm ∧
    (M (e a.1)).en (q a).1 (q a).2 ∧ (q' a).1 ∈ (M (e a.1)).resp (q a).1 (q a).2), ?_, fun x => ?_⟩
  · refine Computable.computablePred ?_
    simp only [Bool.decide_or, Bool.decide_and]
    refine hor.comp (Primrec.nat_lt.decide.to_comp.comp hlen (.const 2)) (hand.comp
      (hor.comp ?_ ((Primrec.eq (α := ℕ)).decide.to_comp.comp hq1 (hs.comp .fst)))
      (hand.comp (h.adm.decide.comp (hex.pair hq1)) (hand.comp
        (h.en.decide.comp ((hex.pair hq1).pair hq2))
        (h.resp.decide.comp (((hex.pair hq1).pair hq2).pair (Computable.fst.comp hq'))))))
    simpa using Primrec.not.to_comp.comp
      ((Primrec.eq (α := ℕ)).decide.to_comp.comp hlen (.const 2))
  · have step : ∀ (f : ℕ → ℕ) n, q (x, (List.range (n + 2)).map f) = (f n).unpair ∧
        q' (x, (List.range (n + 2)).map f) = (f (n + 1)).unpair := fun f n => by
      simp [q, q', List.getD]
    constructor
    · rintro ⟨r, h0, hr⟩
      choose ha c hc ht using hr
      refine ⟨fun n => Nat.pair (r n) (c n), fun n => ?_⟩
      obtain _ | _ | n := n
      · simp
      · simp
      · refine .inr ?_
        simp only [step, Nat.unpair_pair]
        refine ⟨?_, ha n, hc n, ht n⟩
        obtain _ | n := n
        · exact .inr h0
        · simp
    · rintro ⟨f, hf⟩
      have hf' := fun n => (hf (n + 2)).resolve_left (by simp)
      simp only [step] at hf'
      exact ⟨fun n => (f n).unpair.1, (hf' 0).1.resolve_left (by simp),
        fun n => ⟨(hf' n).2.1, _, (hf' n).2.2⟩⟩

end Cascade.ChoiceSystem.Predecessor
