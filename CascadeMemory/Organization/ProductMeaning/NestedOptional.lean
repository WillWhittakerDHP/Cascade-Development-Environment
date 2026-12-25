import CascadeMemory.Organization.ProductMeaning.OptionalComponents

/-!
# Optional components at every level

`OptOrd` takes the optional product `Opt` at every partitioned blob of a presentation, where `OptMeans` takes it at one
and fills the entries with Harel meanings.  A blob has an optional configuration iff it has a constituent
(`optOrd_nonempty_iff`), and exactly its constituents occur in its configurations (`exists_occurs_iff`).  Harel's
meaning is contained in it, with every entry present (`ordMeans_optOrd`), and it is `OptMeans` at a partitioned blob
with nothing partitioned inside (`optOrd_iff_optMeans`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.OptionalComponents
open Cascade.FinHigraph

/-- A nested configuration with absent entries: a domain element, or a tuple whose entries may be absent. -/
inductive OVal (D : Type) where
  | atom (d : D)
  | tup (es : List (Option (OVal D)))

/-- `b` occurs in a configuration, at some depth. -/
inductive OVal.Occurs {D : Type} (b : D) : OVal D → Prop
  | atom : Occurs b (.atom b)
  | tup {es : List (Option (OVal D))} {v : OVal D} : some v ∈ es → Occurs b v → Occurs b (.tup es)

variable {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D)

mutual
/-- **The compositional optional meaning**: the clauses of `OrdMeans`, except that at a partitioned blob an entry may be
absent, though not all of them. -/
inductive OptOrd : Fin n → OVal D → Prop
  | atom {x : Fin n} {d : D} : H.sub x = [] → d ∈ μ x → OptOrd x (.atom d)
  | union {x y : Fin n} {v : OVal D} :
      H.sub x ≠ [] → H.partitioned x = false → y ∈ H.sub x → OptOrd y v → OptOrd x v
  | prod {x : Fin n} {os : List (Option (OVal D))} :
      H.partitioned x = true → OptOrdTup x (H.labels x) os → (∃ w, some w ∈ os) → OptOrd x (.tup os)
/-- One entry per component, absent or drawn from the union of that component's optional meanings. -/
inductive OptOrdTup : Fin n → List ℕ → List (Option (OVal D)) → Prop
  | nil {x : Fin n} : OptOrdTup x [] []
  | absent {x : Fin n} {c : ℕ} {cs : List ℕ} {os : List (Option (OVal D))} :
      OptOrdTup x cs os → OptOrdTup x (c :: cs) (none :: os)
  | present {x y : Fin n} {c : ℕ} {cs : List ℕ} {v : OVal D} {os : List (Option (OVal D))} :
      y ∈ H.component x c → OptOrd y v → OptOrdTup x cs os → OptOrdTup x (c :: cs) (some v :: os)
end

theorem optOrdTup_iff {x : Fin n} (cs : List ℕ) (os : List (Option (OVal D))) :
    OptOrdTup H μ x cs os ↔ Opt0 (cs.map fun c w => ∃ y ∈ H.component x c, OptOrd H μ y w) os := by
  induction cs generalizing os with
  | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | absent h => exact .cons (fun _ e => by cases e) ((ih _).1 h)
      | present hy hm h => exact .cons (fun _ e => by cases e; exact ⟨_, hy, hm⟩) ((ih _).1 h)
    · intro h
      cases h with
      | @cons _ o _ _ h1 h2 =>
        cases o with
        | none => exact .absent ((ih _).2 h2)
        | some w => obtain ⟨y, hy, hm⟩ := h1 w rfl; exact .present hy hm ((ih _).2 h2)

theorem optOrd_partitioned_iff {x : Fin n} (hp : H.partitioned x = true) (v : OVal D) :
    OptOrd H μ x v ↔
      ∃ os, v = .tup os ∧ Opt ((H.labels x).map fun c w => ∃ y ∈ H.component x c, OptOrd H μ y w) os := by
  constructor
  · intro h
    cases h with
    | atom h => rw [H.partitioned_false_of_sub_nil h] at hp; cases hp
    | union _ h => rw [hp] at h; cases h
    | prod _ h hw => exact ⟨_, rfl, (optOrdTup_iff H μ _ _).1 h, hw⟩
  · rintro ⟨os, rfl, h, hw⟩; exact .prod hp ((optOrdTup_iff H μ _ _).2 h) hw

theorem occurs_constituent {x : Fin n} {v : OVal D} (h : OptOrd H μ x v) :
    (∃ b, v.Occurs b) ∧ ∀ b, v.Occurs b → ConstituentOf H μ x b := by
  induction h using OptOrd.rec (motive_2 := fun x _ os _ => ∀ w, some w ∈ os →
    (∃ b, w.Occurs b) ∧ ∀ b, w.Occurs b → ConstituentOf H μ x b) with
  | atom h hd => exact ⟨⟨_, .atom⟩, fun b hb => by cases hb; exact ⟨_, .refl, h, hd⟩⟩
  | union _ _ hy _ ih => exact ⟨ih.1, fun b hb => let ⟨a, ha, h⟩ := ih.2 b hb; ⟨a, .head hy ha, h⟩⟩
  | prod _ _ hw ih =>
    obtain ⟨w, hw⟩ := hw
    exact ⟨let ⟨b, hb⟩ := (ih w hw).1; ⟨b, .tup hw hb⟩,
      fun b hb => by cases hb with | tup h hb => exact (ih _ h).2 b hb⟩
  | nil _ h => simp at h
  | absent _ ih _ h => exact ih _ (by simpa using h)
  | present hy _ _ ih ih' _ hw =>
    rcases List.mem_cons.1 hw with e | hw
    · cases e
      exact ⟨ih.1, fun b hb => let ⟨a, ha, h⟩ := ih.2 b hb; ⟨a, .head (H.mem_sub_of_mem_component hy) ha, h⟩⟩
    · exact ih' _ hw

theorem exists_occurs_iff (x : Fin n) (b : D) : (∃ v, OptOrd H μ x v ∧ v.Occurs b) ↔ ConstituentOf H μ x b := by
  constructor
  · rintro ⟨v, h, hb⟩; exact (occurs_constituent H μ h).2 b hb
  · rintro ⟨a, ha, hat, hb⟩
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨_, .atom hat hb, .atom⟩
    | @head x y hy _ ih =>
      obtain ⟨v, hv, ho⟩ := ih
      change y ∈ H.sub x at hy
      cases hp : H.partitioned x
      · exact ⟨v, .union (List.ne_nil_of_mem hy) hp hy hv, ho⟩
      · obtain ⟨os, h, hw⟩ := opt0_single (M := fun w => ∃ z ∈ H.component x (H.comp x y), OptOrd H μ z w)
          ⟨y, (H.mem_component_iff _ _ _).2 ⟨hy, rfl⟩, hv⟩
          ((H.labels x).map fun c w => ∃ z ∈ H.component x c, OptOrd H μ z w)
          (List.mem_map.2 ⟨_, List.mem_dedup.2 (List.mem_map_of_mem hy), rfl⟩)
        exact ⟨_, (optOrd_partitioned_iff H μ hp _).2 ⟨os, rfl, h, v, hw⟩, .tup hw ho⟩

theorem optOrd_nonempty_iff (x : Fin n) : (∃ v, OptOrd H μ x v) ↔ ∃ b, ConstituentOf H μ x b := by
  simp only [← exists_occurs_iff]
  exact ⟨fun ⟨v, h⟩ => let ⟨b, hb⟩ := (occurs_constituent H μ h).1; ⟨b, v, h, hb⟩, fun ⟨_, v, h, _⟩ => ⟨v, h⟩⟩

mutual
/-- A nested configuration read with every entry present. -/
def embed {D : Type} : Value D → OVal D
  | .atom d => .atom d
  | .tup vs => .tup (embedList vs)
/-- The entries of a tuple, all present. -/
def embedList {D : Type} : List (Value D) → List (Option (OVal D))
  | [] => []
  | v :: vs => some (embed v) :: embedList vs
end

variable {H μ} in
theorem ordMeans_optOrd {x : Fin n} {v : Value D} (h : OrdMeans H μ x v) : OptOrd H μ x (embed v) := by
  induction h using OrdMeans.rec (motive_2 := fun x cs vs _ =>
    OptOrdTup H μ x cs (embedList vs) ∧ (cs ≠ [] → ∃ w, some w ∈ embedList vs)) with
  | atom h hd => rw [embed]; exact .atom h hd
  | union a b c _ ih => exact .union a b c ih
  | prod hp _ ih =>
    rw [embed]
    exact .prod hp ih.1 (ih.2 fun e => by simp [partitioned, e] at hp)
  | nil => rw [embedList]; exact ⟨.nil, fun h => absurd rfl h⟩
  | cons hy _ _ ih ih' => rw [embedList]; exact ⟨.present hy ih ih'.1, fun _ => ⟨_, List.mem_cons_self⟩⟩

theorem optOrd_iff_ordMeans {x : Fin n} (hx : ∀ y, H.SubStar x y → H.partitioned y = false) (v : OVal D) :
    OptOrd H μ x v ↔ ∃ w, v = embed w ∧ OrdMeans H μ x w := by
  constructor
  · intro h
    induction h using OptOrd.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h hd => exact ⟨.atom _, by rw [embed], .atom h hd⟩
    | union a b hy _ ih =>
      obtain ⟨w, e, hw⟩ := ih fun z hz => hx z (.head hy hz)
      exact ⟨w, e, .union a b hy hw⟩
    | prod hp => rw [hx _ .refl] at hp; cases hp
    | nil | absent | present => trivial
  · rintro ⟨w, rfl, h⟩; exact ordMeans_optOrd h

theorem optOrd_iff_optMeans {x : Fin n} (hp : H.partitioned x = true)
    (hx : ∀ y ∈ H.sub x, ∀ z, H.SubStar y z → H.partitioned z = false) (v : OVal D) :
    OptOrd H μ x v ↔ ∃ os, v = .tup (os.map (Option.map embed)) ∧ OptMeans H μ x os := by
  have hc (c : ℕ) (w : OVal D) :
      (∃ y ∈ H.component x c, OptOrd H μ y w) ↔ ∃ u, w = embed u ∧ compM H μ x c u := by
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨u, e, hu⟩ := (optOrd_iff_ordMeans H μ (hx y (H.mem_sub_of_mem_component hy)) w).1 h
      exact ⟨u, e, y, hy, hu⟩
    · rintro ⟨u, rfl, y, hy, hu⟩; exact ⟨y, hy, ordMeans_optOrd hu⟩
  have key (cs : List ℕ) (os : List (Option (OVal D))) :
      Opt0 (cs.map fun c w => ∃ y ∈ H.component x c, OptOrd H μ y w) os ↔
        ∃ us, os = us.map (Option.map embed) ∧ Opt0 (cs.map (compM H μ x)) us := by
    simp only [hc]
    induction cs generalizing os with
    | nil =>
      constructor
      · intro h; cases h; exact ⟨[], rfl, .nil⟩
      · rintro ⟨us, rfl, h⟩; cases h; exact .nil
    | cons c cs ih =>
      constructor
      · intro h
        cases h with
        | @cons _ o _ _ h1 h2 =>
          obtain ⟨us, rfl, hu⟩ := (ih _).1 h2
          cases o with
          | none => exact ⟨none :: us, rfl, .cons (fun _ e => by cases e) hu⟩
          | some w =>
            obtain ⟨u, rfl, h⟩ := h1 w rfl
            exact ⟨some u :: us, rfl, .cons (fun _ e => by cases e; exact h) hu⟩
      · rintro ⟨us, rfl, h⟩
        cases h with
        | @cons _ o _ us h1 h2 =>
          refine .cons (fun w e => ?_) ((ih _).2 ⟨us, rfl, h2⟩)
          obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
          exact ⟨u, rfl, h1 u rfl⟩
  rw [optOrd_partitioned_iff H μ hp]
  constructor
  · rintro ⟨_, rfl, h, w, hw⟩
    obtain ⟨us, rfl, hu⟩ := (key _ _).1 h
    obtain ⟨o, ho, e⟩ := List.mem_map.1 hw
    obtain ⟨u, rfl, -⟩ := Option.map_eq_some_iff.1 e
    exact ⟨us, rfl, hp, hu, u, ho⟩
  · rintro ⟨us, rfl, -, hu, u, hm⟩
    exact ⟨_, rfl, (key _ _).2 ⟨us, rfl, hu⟩, embed u, List.mem_map.2 ⟨_, hm, rfl⟩⟩

end Cascade.Organization.ProductMeaning.OptionalComponents
