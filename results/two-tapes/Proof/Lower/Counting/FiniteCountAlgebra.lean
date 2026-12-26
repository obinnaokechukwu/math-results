module

public import WindowBits

@[expose] public section

/-! Finite unions, constant fibers and finite products of actual window events. -/

namespace TwoTapes.WindowList

open scoped BigOperators

@[instance_reducible] private noncomputable def eventInstance {X : Type*} [Fintype X] (P : X → Prop) :
    Fintype {x : X // P x} :=
  @Subtype.fintype X P (fun x => Classical.propDecidable (P x)) inferInstance

/-- The actual cardinal is independent of the Fintype instance used to enumerate
the same subtype. This is explicit, not a definitional-equality assumption. -/
theorem countWhere_eq_card {X : Type*} [Fintype X] (P : X → Prop)
    (F : Fintype {x : X // P x}) : countWhere P = @Fintype.card _ F := by
  change @Fintype.card _ (eventInstance P) = _
  exact @Fintype.card_congr _ _ (eventInstance P) F (Equiv.refl _)

private theorem countWhere_filter {X : Type*} [Fintype X] (P : X → Prop)
    [DecidablePred P] : countWhere P = (Finset.univ.filter P).card := calc
  _ = Fintype.card {x : X // P x} := countWhere_eq_card P _
  _ = _ := Fintype.card_subtype P

/-- Equal events have equal finite counts. -/
theorem countWhere_congr {X : Type*} [Fintype X] {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q x) : countWhere P = countWhere Q :=
  congrArg countWhere (funext fun x => propext (h x))

/-- Counting measure of the full finite set. -/
theorem countWhere_true {X : Type*} [Fintype X] :
    countWhere (fun _ : X => True) = Fintype.card X := by
  rw [countWhere_filter]
  simp

/-- Finite union bound on actual event sizes, including coincident events. -/
theorem countWhere_exists_le {I X : Type*} [Fintype I] [Fintype X]
    (P : I → X → Prop) :
    countWhere (fun x => ∃ i, P i x) ≤ ∑ i, countWhere (P i) := by
  classical
  let f (i : I) : Finset X := Finset.univ.filter (P i)
  have hsets : (Finset.univ.filter (fun x => ∃ i, P i x)) =
      (Finset.univ : Finset I).biUnion f := by
    ext x
    simp [f]
  rw [countWhere_filter, hsets]
  calc
    _ ≤ ∑ i : I, (f i).card := Finset.card_biUnion_le
    _ = _ := by
      exact Finset.sum_congr rfl fun i _ => (countWhere_filter (P i)).symm

/-- Taking a preimage multiplies the size of the target event when every
fiber has the same cardinality. -/
theorem countWhere_constant_fibers {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (P : Y → Prop) (c : Nat)
    (hc : ∀ y, countWhere (fun x => f x = y) = c) :
    countWhere (fun x => P (f x)) = countWhere P * c := by
  classical
  let E : {x : X // P (f x)} ≃ Σ y : {y : Y // P y}, {x : X // f x = y.val} :=
    { toFun := fun x => ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun a => ⟨a.2.val, by rw [a.2.property]; exact a.1.property⟩
      left_inv := by intro x; rfl
      right_inv := by
        rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
        change f x = y at hx
        subst y
        rfl }
  calc
    _ = Fintype.card {x : X // P (f x)} := countWhere_eq_card _ _
    _ = Fintype.card (Σ y : {y : Y // P y}, {x : X // f x = y.val}) :=
      Fintype.card_congr E
    _ = ∑ y : {y : Y // P y}, countWhere (fun x : X => f x = y.val) := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun y _ => (countWhere_eq_card _ _).symm
    _ = countWhere P * c := by
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
      rw [countWhere_eq_card P _]

/-- The finite product cardinality, proved with the product of the actual
event subtypes. -/
theorem countWhere_forall {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (P : I → X → Prop) :
    countWhere (fun f : I → X => ∀ i, P i (f i)) = ∏ i, countWhere (P i) := by
  classical
  calc
    _ = Fintype.card {f : I → X // ∀ i, P i (f i)} := countWhere_eq_card _ _
    _ = Fintype.card (∀ i : I, {x : X // P i x}) :=
      Fintype.card_congr Equiv.subtypePiEquivPi
    _ = _ := by
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ => (countWhere_eq_card _ _).symm

end TwoTapes.WindowList
