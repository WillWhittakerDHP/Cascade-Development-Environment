import Form.JointPotential

/-!
# When type content and role bindings are needed

A semantic standard for the needs that come from no domain slot.  A bearer's membership in a type matters when changing
that membership alone changes what some situation contributes to the question (`MembershipMatters`); its role bindings
matter when completing them, or supplying the missing entry, changes how a situation meeting all other conditions is
read (`BindingsMatter`).  Where the membership matters, an entry whose bindings leave the type's necessary or sufficient
content unread is needed as a missing one is (`Examples.membership_question_needs_completion`).
The needed supplies (`SupplyNeeded`) are among those that `Form.Joint.JInput.nonSlotNeeds` finds as written
(`SupplyNeeded.mem`), and constraint lists equivalent under every supply of typing entries need the same ones
(`supplyNeeded_repackage`).  Equivalence under the present entries alone is not enough
(`Examples.consEquiv_not_supplyNeeded`).

The standard asks what is read, not what an entry would impose: an entry that is not needed can still change the verdict
when supplied, since its type content is then a further condition (`Examples.unneeded_entry_changes_verdict`).
`nonSlotNeeds` lists the entries that declared supertypes and identified slots call for whether or not they matter; they
are needed here only if they are read.
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput

variable (J : JInput) (q : JQ)

open Classical in
/-- What the situation `s` gives the question under the reading `σ` of the slots: its answer, or nothing if it is not
admitted. -/
noncomputable def contribution (s : JSit) (σ : String → List ℕ → Prop) : Option Ans :=
  if J.AdmUnder s σ then some (J.jAnsS s q σ) else none

/-- Under some reading of the slots, two situations that differ only in whether `b` is a `t` contribute differently. -/
def MembershipMatters (b : ℕ) (t : String) : Prop :=
  ∃ σ, ∃ s s' : JSit, s'.ref = s.ref ∧ s'.G = s.G ∧ s'.v.attr = s.v.attr ∧ s'.v.prop = s.v.prop ∧
    s'.v.slot = s.v.slot ∧ (∀ b' t', (b', t') ≠ (b, t) → s'.v.mem b' t' = s.v.mem b' t') ∧
    contribution J q s σ ≠ contribution J q s' σ

/-- Some typing entries that extend the role bindings of `b` as a `t`, or supply them where there are none, and leave
every other binding alone, change the contribution of a situation that meets every condition other than the constraints
with either list of entries. -/
def BindingsMatter (b : ℕ) (t : String) : Prop :=
  ∃ l : List (ℕ × String × List (ℕ × ℕ)),
    (∀ b' t', (b', t') ≠ (b, t) → ({ J with typing := l } : JInput).bindingOf b' t' = J.bindingOf b' t') ∧
    (∀ β, J.bindingOf b t = some β → ∃ β', ({ J with typing := l } : JInput).bindingOf b t = some β' ∧ β <+: β') ∧
    ∃ σ s, J.Frame s ∧ ({ J with typing := l } : JInput).Frame s ∧
      contribution J q s σ ≠ contribution { J with typing := l } q s σ

/-- The item `n` is an entry that is missing where the membership or the bindings matter, or the completion of an
entry whose bindings matter, or which leaves type content unread where the membership matters. -/
def SupplyNeeded (n : JNeed) : Prop :=
  ∃ b t, J.hasEntry b t = false ∧ (MembershipMatters J q b t ∨ BindingsMatter J q b t) ∧ n = J.missingEntry b t ∨
    J.hasEntry b t = true ∧ (BindingsMatter J q b t ∨ MembershipMatters J q b t ∧
      ∃ e ∈ J.typing, e.1 = b ∧ e.2.1 = t ∧ (J.necLf e = none ∨ J.suffLf e = none)) ∧ n = .binding b t

variable {J q}

theorem holds_of_atoms {P : Pres} {G G' : Comp} {v v' : Val} {φ : Lf}
    (h : ∀ a ∈ φ.atoms, P.AHolds G v a ↔ P.AHolds G' v' a) : φ.holds P G v ↔ φ.holds P G' v' := by
  rw [Lf.holds_iff_eval, Lf.holds_iff_eval, Lf.eval_congr φ fun a ha =>
    Bool.eq_iff_iff.2 (Pres.truth_iff.trans ((h a ha).trans Pres.truth_iff.symm))]

theorem trF_atoms_sub (ρ : ℕ → Option ℕ) {sl sl' : String → List ℕ → Lf} (h : ∀ n args, (sl n args).atoms = []) :
    ∀ φ, (J.trF ρ sl φ).atoms ⊆ (J.trF ρ sl' φ).atoms
  | .not p => trF_atoms_sub ρ h p
  | .and p q => by
      simp only [trF, Lf.atoms]
      exact List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (trF_atoms_sub ρ h p m),
        fun _ m => List.mem_append_right _ (trF_atoms_sub ρ h q m)⟩
  | .or p q => by
      simp only [trF, Lf.atoms]
      exact List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (trF_atoms_sub ρ h p m),
        fun _ m => List.mem_append_right _ (trF_atoms_sub ρ h q m)⟩
  | .slot n Ds => by simp only [trF]; cases Ds.mapM ρ <;> simp [h, Lf.atoms]
  | .tt | .ff | .denotes _ | .refIs _ _ | .coref _ _ | .attrIs _ _ _ | .route _ _ _ | .exists_ _ | .member _ _
  | .role _ _ _ | .disputes _ _ _ => fun _ m => m

theorem contribution_congr {K : JInput} {s s' : JSit} {σ : String → List ℕ → Prop}
    (ha : J.AdmUnder s σ ↔ K.AdmUnder s' σ) (hp : J.jholdsS s σ q.pre ↔ K.jholdsS s' σ q.pre)
    (hb : J.jholdsS s σ q.body ↔ K.jholdsS s' σ q.body) : contribution J q s σ = contribution K q s' σ := by
  unfold contribution jAnsS
  rw [propext ha, propext hp, propext hb]

theorem mem_memAtoms_of_matters {b : ℕ} {t : String} (h : MembershipMatters J q b t) :
    (b, t) ∈ ({ J with meanings := [], contracts := [] } : JInput).memAtoms q := by
  classical
  obtain ⟨σ, ⟨ρ, G, v⟩, ⟨ρ', G', v'⟩, h1, h2, ha, hpr, hsl, hm, hne⟩ := h
  dsimp only at h1 h2 ha hpr hsl hm
  replace h1 := h1.symm; replace h2 := h2.symm; subst h1 h2
  by_contra hno
  apply hne
  by_cases hρ : ∀ d, ρ d ∈ J.candOf d
  swap
  · have (w : Val) : ¬ J.AdmUnder ⟨ρ, G, w⟩ σ := fun a => hρ a.dom
    simp [contribution, this]
  let K : JInput := { J with meanings := [], contracts := [] }
  obtain ⟨hl, hr⟩ := K.rho_mem (ρ := ρ) hρ
  have hat : Atom.mem b t ∉ (K.engineLf q ((List.range J.nDesc).map ρ)).atoms := fun hm =>
    hno (List.mem_flatMap.2 ⟨_, hl, Lf.mem_memOf.2 hm⟩)
  have agree {φ : Lf} (hφ : φ.atoms ⊆ (K.engineLf q ((List.range J.nDesc).map ρ)).atoms) :
      φ.holds J.pres G v ↔ φ.holds J.pres G v' := holds_of_atoms fun a hx => by
    cases a with
    | mem b' t' =>
      have : (b', t') ≠ (b, t) := by rintro ⟨⟩; exact hat (hφ hx)
      simp only [Pres.AHolds]; rw [hm _ _ this]
    | _ => simp_all [Pres.AHolds]
  let sl : String → List ℕ → Lf := fun n args => if σ n args then .tt else .ff
  have hs (w : Val) (n args) : (sl n args).holds J.pres G w ↔ σ n args := by
    by_cases h : σ n args <;> simp [sl, h, Lf.holds]
  have sub (φ : JF) : (J.trF ρ sl φ).atoms ⊆ (K.trF ρ K.slotSupplied φ).atoms := by
    have e : ∀ φ, K.trF ρ sl φ = J.trF ρ sl φ := fun φ => by induction φ <;> simp_all [trF, roleLf, bindingOf, K]
    rw [← e]; exact trF_atoms_sub ρ (fun n args => by by_cases h : σ n args <;> simp [sl, h, Lf.atoms]) φ
  have eng : (K.engineLf q ((List.range J.nDesc).map ρ)).atoms = (K.consLf ρ).atoms ++
      ((K.trF ρ K.slotSupplied q.pre).atoms ++ (K.trF ρ K.slotSupplied q.body).atoms) := by
    simp only [engineLf, Lf.atoms]; rw [show rhoOf ((List.range J.nDesc).map ρ) = ρ from hr]
  have rd (φ : JF) (hφ : (K.trF ρ K.slotSupplied φ).atoms ⊆ (K.engineLf q ((List.range J.nDesc).map ρ)).atoms) :
      J.jholdsS ⟨ρ, G, v⟩ σ φ ↔ J.jholdsS ⟨ρ, G, v'⟩ σ φ := by
    rw [J.trF_correct ρ G v sl σ (hs v), J.trF_correct ρ G v' sl σ (hs v')]
    exact agree fun _ hx => hφ (sub φ hx)
  have cons {ψ : Lf} (h : ψ ∈ [K.existLf ρ, Lf.conj (K.reports.map (K.reportLf ρ)),
      Lf.conj (K.constraints.map (K.trF ρ K.slotSupplied)), K.typingLf]) :
      ψ.atoms ⊆ (K.engineLf q ((List.range J.nDesc).map ρ)).atoms := fun a ha => by
    rw [eng]; exact List.mem_append_left _ ((Lf.mem_atoms_conj _).2 ⟨ψ, h, ha⟩)
  refine contribution_congr ?_ (rd _ fun a ha => by rw [eng]; simp [ha]) (rd _ fun a ha => by rw [eng]; simp [ha])
  have hrep (r) (hr : r ∈ J.reports) : J.reportOK ⟨ρ, G, v⟩ r ↔ J.reportOK ⟨ρ, G, v'⟩ r := by
    rw [J.reportOK_iff, J.reportOK_iff]
    exact agree fun a ha => cons (.tail _ (.head _)) ((Lf.mem_atoms_conj _).2 ⟨_, List.mem_map_of_mem hr, ha⟩)
  have hcon (c) (hc : c ∈ J.constraints) : J.jholdsS ⟨ρ, G, v⟩ σ c ↔ J.jholdsS ⟨ρ, G, v'⟩ σ c :=
    rd c fun a ha => cons (.tail _ (.tail _ (.head _))) ((Lf.mem_atoms_conj _).2 ⟨_, List.mem_map_of_mem hc, ha⟩)
  have hty : J.typingOK ⟨ρ, G, v⟩ ↔ J.typingOK ⟨ρ, G, v'⟩ := by
    rw [J.typingOK_iff, J.typingOK_iff]; exact agree (cons (ψ := K.typingLf) (by simp))
  constructor
  · exact fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, fun r hr => (hrep r hr).1 (d r hr),
      fun r hr => (hcon r hr).1 (e r hr), hty.1 f⟩
  · exact fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, fun r hr => (hrep r hr).2 (d r hr),
      fun r hr => (hcon r hr).2 (e r hr), hty.2 f⟩

theorem inst_mono {τ : Type} {f g : τ → Option ℕ} (h : ∀ u x, f u = some x → g u = some x) :
    ∀ {φ : SF τ} {ψ : Lf}, φ.inst f = some ψ → φ.inst g = some ψ := by
  have hM : ∀ {S : List τ} {S'}, S.mapM f = some S' → S.mapM g = some S' := by
    intro S
    induction S with
    | nil => simp
    | cons a S ih =>
      intro S' hS
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS ⊢
      obtain ⟨x, hx, y, hy, e⟩ := hS; exact ⟨x, h _ _ hx, y, ih hy, e⟩
  intro φ
  induction φ with
  | tt | ff => exact id
  | atom a =>
    intro ψ hψ
    simp only [SF.inst, Option.map_eq_some_iff] at hψ ⊢
    obtain ⟨a', ha, rfl⟩ := hψ
    refine ⟨a', ?_, rfl⟩
    cases a with
    | route S T ℓ =>
      simp only [SAtom.inst] at ha ⊢
      split at ha
      · next h1 h2 => rw [hM h1, hM h2]; exact ha
      · cases ha
    | _ =>
      simp only [SAtom.inst, Option.map_eq_some_iff] at ha ⊢
      obtain ⟨x, hx, e⟩ := ha; exact ⟨x, h _ _ hx, e⟩
  | not p ih =>
    intro ψ hψ
    simp only [SF.inst, Option.map_eq_some_iff] at hψ ⊢
    obtain ⟨a', ha, rfl⟩ := hψ; exact ⟨a', ih ha, rfl⟩
  | and p q ih1 ih2 | or p q ih1 ih2 =>
    intro ψ hψ
    simp only [SF.inst] at hψ ⊢
    split at hψ
    · next h1 h2 => rw [ih1 h1, ih2 h2]; exact hψ
    · cases hψ

theorem read_of_bindingsMatter {b : ℕ} {t : String} (h : BindingsMatter J q b t) :
    ∃ φ ∈ q.pre :: q.body :: J.constraints, ∃ d ψ, (d, t, ψ) ∈ JF.roles φ ∧ some b ∈ J.candOf d ∧
      J.roleLf b t ψ = none := by
  obtain ⟨l, hoff, hon, σ, s, hf, hf', hne⟩ := h
  by_contra hno
  push Not at hno
  have key : ∀ φ : JF, (∀ r ∈ JF.roles φ, r.2.1 = t → some b ∈ J.candOf r.1 → J.roleLf b t r.2.2 ≠ none) →
      (J.jholdsS s σ φ ↔ ({ J with typing := l } : JInput).jholdsS s σ φ) := by
    intro φ
    induction φ with
    | role d t' ψ =>
      intro hφ
      simp only [jholdsS]
      refine exists_congr fun b' => and_congr_right fun hb => ?_
      suffices e : ({ J with typing := l } : JInput).roleLf b' t' ψ = J.roleLf b' t' ψ by rw [e]
      by_cases hbt : (b', t') = (b, t)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbt
        obtain ⟨χ, hχ⟩ := Option.ne_none_iff_exists'.1 (hφ (d, t', ψ) (by simp [JF.roles]) rfl (hb ▸ hf.dom d))
        rw [hχ]
        simp only [roleLf, Option.bind_eq_some_iff] at hχ ⊢
        obtain ⟨β, hβ, hi⟩ := hχ
        obtain ⟨β', hβ', γ, rfl⟩ := hon β hβ
        refine ⟨_, hβ', inst_mono (fun u x hu => ?_) hi⟩
        cases u with
        | role j =>
          simp only [termF, Hyp.inst, Hyp.refOf, Option.map_eq_some_iff] at hu ⊢
          obtain ⟨p, hp, e⟩ := hu
          exact ⟨p, by rw [List.find?_append, hp]; rfl, e⟩
        | _ => exact hu
      · simp only [roleLf, hoff _ _ hbt]
    | not p ih => intro hφ; exact not_congr (ih hφ)
    | and p q ih1 ih2 =>
      intro hφ
      exact and_congr (ih1 fun r hr => hφ r (by simp [JF.roles, hr])) (ih2 fun r hr => hφ r (by simp [JF.roles, hr]))
    | or p q ih1 ih2 =>
      intro hφ
      exact or_congr (ih1 fun r hr => hφ r (by simp [JF.roles, hr])) (ih2 fun r hr => hφ r (by simp [JF.roles, hr]))
    | _ => intro _; exact Iff.rfl
  have key' (φ) (hφ : φ ∈ q.pre :: q.body :: J.constraints) := key φ fun ⟨d, t', ψ⟩ hr ht hc => by
    subst ht; exact hno φ hφ d ψ hr hc
  refine hne (contribution_congr ?_ (key' _ (by simp)) (key' _ (by simp)))
  rw [admUnder_frame, admUnder_frame]
  exact and_congr (iff_of_true hf hf') (forall₂_congr fun c hc => key' c (by simp [hc]))

theorem SupplyNeeded.mem {n : JNeed} (h : SupplyNeeded J q n) : n ∈ J.nonSlotNeeds q := by
  have hmiss (b t) : (J.missingEntry b t).isSlotMeaning = false := by
    unfold missingEntry; split <;> rfl
  have lift {m} (hs : m.isSlotMeaning = false)
      (hm : m ∈ ({ J with meanings := [], contracts := [] } : JInput).needsBase q) :
      m ∈ J.nonSlotNeeds q :=
    List.mem_filter.2 ⟨List.mem_dedup.2 (List.mem_append_left _ hm), by simp [hs]⟩
  obtain ⟨b, t, ⟨he, hm, rfl⟩ | ⟨he, hm, rfl⟩⟩ := h
  · refine lift (hmiss b t) ?_
    unfold needsBase
    simp only [List.mem_append]
    rcases hm with hm | hm
    · exact .inl (.inl (.inl (.inr (List.mem_filterMap.2 ⟨_, mem_memAtoms_of_matters hm, by
        rw [if_neg]; · rfl
        exact ne_true_of_eq_false he⟩))))
    · obtain ⟨φ, hφ, d, ψ, hr, hc, -⟩ := read_of_bindingsMatter hm
      refine .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2
        ⟨(d, t), List.mem_flatMap.2 ⟨φ, hφ, roles_members φ hr⟩,
        List.mem_filterMap.2 ⟨some b, hc, ?_⟩⟩))))))
      dsimp only
      rw [if_neg]; · rfl
      exact ne_true_of_eq_false he
  · refine lift rfl ?_
    unfold needsBase
    simp only [List.mem_append]
    obtain hm | ⟨-, e, hm, rfl, rfl, hn⟩ := hm
    swap
    · exact .inl (.inl (.inr (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨hm, by
        simp only [Bool.or_eq_true, Option.isNone_iff_eq_none]; exact hn⟩, rfl⟩)))
    obtain ⟨φ, hφ, d, ψ, hr, hc, hn⟩ := read_of_bindingsMatter hm
    refine .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨(d, t, ψ), List.mem_flatMap.2 ⟨φ, hφ, hr⟩,
        List.mem_filterMap.2 ⟨some b, hc, ?_⟩⟩)))))
    dsimp only
    rw [if_pos]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact ⟨he, hn⟩

theorem contribution_repackage {cs : List JF} (h : J.ConsEquiv cs) (s : JSit) (σ : String → List ℕ → Prop) :
    contribution { J with constraints := cs } q s σ = contribution J q s σ := by
  have hj := J.jholdsS_congr (J' := { J with constraints := cs }) rfl rfl s σ
  refine contribution_congr ?_ (hj _) (hj _)
  rw [admUnder_frame, admUnder_frame]
  have hF : ({ J with constraints := cs } : JInput).Frame s ↔ J.Frame s :=
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hF]
  exact and_congr_right fun f => (forall₂_congr fun c _ => hj c).trans (h s f σ).symm

theorem supplyNeeded_repackage {cs : List JF} (h : ∀ l, ({ J with typing := l } : JInput).ConsEquiv cs) (n : JNeed) :
    SupplyNeeded { J with constraints := cs } q n ↔ SupplyNeeded J q n := by
  have hJ : J.ConsEquiv cs := h J.typing
  have hF : ({ J with constraints := cs } : JInput).Frame = J.Frame := funext fun s => propext
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  have hF' (l) : ({ J with constraints := cs, typing := l } : JInput).Frame = ({ J with typing := l } : JInput).Frame :=
    funext fun s => propext ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  have h1 (b t) : MembershipMatters { J with constraints := cs } q b t ↔ MembershipMatters J q b t := by
    simp only [MembershipMatters, contribution_repackage hJ]
  have h2 (b t) : BindingsMatter { J with constraints := cs } q b t ↔ BindingsMatter J q b t := by
    have this (l s σ) : contribution { J with constraints := cs, typing := l } q s σ =
        contribution { J with typing := l } q s σ := contribution_repackage (h l) s σ
    simp only [BindingsMatter, contribution_repackage hJ, this, hF, hF']
    rfl
  simp only [SupplyNeeded, h1, h2]
  rfl

end Cascade.Form.Joint
