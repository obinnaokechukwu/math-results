module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-! # Affine point–nonvertical-line incidence (§6.2)
The incidence graph used in the palette allocation has equal degree on both
sides and no four-cycle. The balancing proof uses an explicit equal half
partition; that partition must subsequently be constructed for the finite
binary field, not assumed in the final theorem. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E]
abbrev Point (E : Type u) := E × E
abbrev Line (E : Type u) := E × E

/-- (a,b) is the nonvertical line y = a*x+b. -/
def Incident (p : Point E) (l : Line E) : Prop := p.2 = l.1 * p.1 + l.2

instance [DecidableEq E] (p : Point E) (l : Line E) : Decidable (Incident p l) :=
  inferInstanceAs (Decidable (p.2 = l.1 * p.1 + l.2))

def pointNeighbors (p : Point E) : {l : Line E // Incident p l} ≃ E where
  toFun l := l.val.1
  invFun a := ⟨(a, p.2 - a * p.1), by simp [Incident]⟩
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.2 - l.val.1 * p.1 = l.val.2
      rw [show p.2 = l.val.1 * p.1 + l.val.2 from l.property]
      ring
  right_inv := fun _ => rfl

def lineNeighbors (l : Line E) : {p : Point E // Incident p l} ≃ E where
  toFun p := p.val.1
  invFun x := ⟨(x, l.1 * x + l.2), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact p.property.symm
  right_inv := fun _ => rfl

theorem point_degree [Fintype E] [DecidableEq E] (p : Point E) :
    Fintype.card {l : Line E // Incident p l} = Fintype.card E :=
  Fintype.card_congr (pointNeighbors p)

theorem line_degree [Fintype E] [DecidableEq E] (l : Line E) :
    Fintype.card {p : Point E // Incident p l} = Fintype.card E :=
  Fintype.card_congr (lineNeighbors l)

/-- Distinct points lying on the same nonvertical line have different
abscissas. -/
theorem abscissa_ne_of_distinct {p q : Point E} {l : Line E}
    (hpq : p ≠ q) (hpl : Incident p l) (hql : Incident q l) : p.1 ≠ q.1 := by
  intro he
  apply hpq
  apply Prod.ext he
  exact hpl.trans (by rw [he]; exact hql.symm)

/-- Distinct points determine at most one nonvertical line. Hence the
bipartite incidence graph is C4-free. -/
theorem common_line_unique {p q : Point E} {l m : Line E}
    (hpq : p ≠ q) (hpl : Incident p l) (hql : Incident q l)
    (hpm : Incident p m) (hqm : Incident q m) : l = m := by
  have hx := abscissa_ne_of_distinct hpq hpl hql
  have h₁ : l.1 * p.1 + l.2 = m.1 * p.1 + m.2 := hpl.symm.trans hpm
  have h₂ : l.1 * q.1 + l.2 = m.1 * q.1 + m.2 := hql.symm.trans hqm
  have hzero : (l.1 - m.1) * (p.1 - q.1) = 0 := by
    calc
      _ = (l.1 * p.1 + l.2) - (l.1 * q.1 + l.2) -
          ((m.1 * p.1 + m.2) - (m.1 * q.1 + m.2)) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  have ha : l.1 = m.1 := sub_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hx))
  apply Prod.ext ha
  rw [ha] at h₁
  exact add_left_cancel h₁

/-- The point sends toward the line exactly when the point's abscissa and
the line's slope have equal half labels; the line sends on other edges. -/
def PointSends (θ : E → Bool) (p : Point E) (l : Line E) : Prop :=
  Incident p l ∧ θ p.1 = θ l.1

def LineSends (θ : E → Bool) (l : Line E) (p : Point E) : Prop :=
  Incident p l ∧ θ p.1 ≠ θ l.1

theorem exclusive_orientation (θ : E → Bool) (p : Point E) (l : Line E)
    (h : Incident p l) :
    (PointSends θ p l ∨ LineSends θ l p) ∧ ¬ (PointSends θ p l ∧ LineSends θ l p) := by
  constructor
  · by_cases e : θ p.1 = θ l.1
    · exact Or.inl ⟨h, e⟩
    · exact Or.inr ⟨h, e⟩
  · intro he
    exact he.2.2 he.1.2

def pointOutgoingEquiv (θ : E → Bool) (p : Point E) :
    {l : Line E // PointSends θ p l} ≃ {a : E // θ p.1 = θ a} where
  toFun l := ⟨l.val.1, l.property.2⟩
  invFun a := ⟨((pointNeighbors p).symm a.val).val, ⟨((pointNeighbors p).symm a.val).property, a.property⟩⟩
  left_inv l := by
    apply Subtype.ext
    change ((pointNeighbors p).symm l.val.1).val = l.val
    exact congrArg (fun t : {m : Line E // Incident p m} => t.val)
      ((pointNeighbors p).left_inv ⟨l.val, l.property.1⟩)
  right_inv a := by
    apply Subtype.ext
    exact (pointNeighbors p).right_inv a.val

def lineOutgoingEquiv (θ : E → Bool) (l : Line E) :
    {p : Point E // LineSends θ l p} ≃ {x : E // θ x ≠ θ l.1} where
  toFun p := ⟨p.val.1, p.property.2⟩
  invFun x := ⟨((lineNeighbors l).symm x.val).val, ⟨((lineNeighbors l).symm x.val).property, x.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    change ((lineNeighbors l).symm p.val.1).val = p.val
    exact congrArg (fun t : {x : Point E // Incident x l} => t.val)
      ((lineNeighbors l).left_inv ⟨p.val, p.property.1⟩)
  right_inv x := by
    apply Subtype.ext
    exact (lineNeighbors l).right_inv x.val

end DoubleCritical.IncidencePlane
