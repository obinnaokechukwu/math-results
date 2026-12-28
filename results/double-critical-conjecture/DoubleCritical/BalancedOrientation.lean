module

public import DoubleCritical.IncidencePlane
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-! # Explicit balanced affine incidence orientation
The half-label construction needs only the even finite field size, so no
Euler orientation theorem or further graph assumptions are used. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]

instance (θ : E → Bool) (p : Point E) (l : Line E) :
    Decidable (PointSends θ p l) :=
  inferInstanceAs (Decidable (Incident p l ∧ θ p.1 = θ l.1))

instance (θ : E → Bool) (l : Line E) (p : Point E) :
    Decidable (LineSends θ l p) :=
  inferInstanceAs (Decidable (Incident p l ∧ θ p.1 ≠ θ l.1))

/-- A chosen even-cardinality equivalence gives the required half labels. -/
noncomputable def halfEquiv (h : ℕ) (hc : Fintype.card E = 2 * h) :
    E ≃ Bool × Fin h :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_prod] using hc)

noncomputable def halfLabel (h : ℕ) (hc : Fintype.card E = 2 * h) : E → Bool :=
  fun x => (halfEquiv h hc x).1

noncomputable def halfFiberEquiv (h : ℕ) (hc : Fintype.card E = 2 * h) (b : Bool) :
    {x : E // halfLabel h hc x = b} ≃ Fin h where
  toFun x := (halfEquiv h hc x.val).2
  invFun j := ⟨(halfEquiv h hc).symm (b,j), by simp [halfLabel]⟩
  left_inv x := by
    apply Subtype.ext
    apply (halfEquiv h hc).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv j := by simp

omit [Field E] [DecidableEq E] in
theorem halfFiber_card (h : ℕ) (hc : Fintype.card E = 2 * h) (b : Bool) :
    Fintype.card {x : E // halfLabel h hc x = b} = h := by
  rw [Fintype.card_congr (halfFiberEquiv h hc b), Fintype.card_fin]

/-- Reversing the equality in a half-fiber changes no elements. -/
def halfFiberSwapEquiv (θ : E → Bool) (b : Bool) :
    {x : E // b = θ x} ≃ {x : E // θ x = b} where
  toFun x := ⟨x.val, x.property.symm⟩
  invFun x := ⟨x.val, x.property.symm⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def oppositeHalfEquiv (θ : E → Bool) (b : Bool) :
    {x : E // θ x ≠ b} ≃ {x : E // θ x = !b} where
  toFun x := ⟨x.val, Bool.eq_not.mpr x.property⟩
  invFun x := ⟨x.val, Bool.eq_not.mp x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem point_outdegree_half (h : ℕ) (hc : Fintype.card E = 2 * h) (p : Point E) :
    Fintype.card {l : Line E // PointSends (halfLabel h hc) p l} = h := by
  rw [Fintype.card_congr (pointOutgoingEquiv (halfLabel h hc) p)]
  rw [Fintype.card_congr (halfFiberSwapEquiv (halfLabel h hc) (halfLabel h hc p.1))]
  exact halfFiber_card h hc _

theorem line_outdegree_half (h : ℕ) (hc : Fintype.card E = 2 * h) (l : Line E) :
    Fintype.card {p : Point E // LineSends (halfLabel h hc) l p} = h := by
  rw [Fintype.card_congr (lineOutgoingEquiv (halfLabel h hc) l)]
  rw [Fintype.card_congr (oppositeHalfEquiv (halfLabel h hc) (halfLabel h hc l.1))]
  exact halfFiber_card h hc _

end DoubleCritical.IncidencePlane
