module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptFiniteCentralCompactCoefficientRows
import TuranConvex.ManuscriptJointCompactLatitudeMinFrequencyBound
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory
open scoped ContDiff
namespace TuranConvex

/-- Geometry-independent finite central compact coefficient min bound, using the exact current A2 rows and the genuine scalar Min estimate. -/
public theorem manuscript_finite_central_compact_coefficient_bound
    (d : ℕ) (δ : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ → ℝ)
    (W : ℝ → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ → ℂ)
    (hΦ : ∀ j : ℕ, ContDiff ℝ j Φ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (hSupp : tsupport W⊆Icc (-7/8:ℝ) (7/8))
    (hData : ∀ s : ℝ, |s|<δ → ∀ θ η : EuclideanSpace ℝ (Fin (d+1)),
      ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      ∀ y : ℝ, |y|≤7/8 → (1/4:ℝ)≤deriv (fun r : ℝ => Φ (s,θ,η,r)) y ) (N : ℕ) :
    ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : EuclideanSpace ℝ (Fin (d+1)),
      ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 → ∀ ν : ℝ, ν≠0 →
      ‖∫ y : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
          Complex.ofReal (Φ (s,θ,η,y))) * (Complex.ofReal (W y)*g (s,θ,η,y))‖ ≤
        C*min 1 ((|ν|⁻¹)^N) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let Z := ℝ × E × E
  let K : Set Z := Icc (-δ) δ ×ˢ (closedBall (0:E) 1 ×ˢ closedBall (0:E) 1)
  let U : Set Z := {u | |u.1|<δ ∧ ‖u.2.1‖=1 ∧ ‖u.2.2‖=1 ∧ inner ℝ u.2.1 u.2.2=0}
  let move := fun u : ℝ × Z => (u.2.1,u.2.2.1,u.2.2.2,u.1)
  let φ : ℝ × Z → ℝ := Φ ∘ move
  let a : ℝ × Z → ℂ := fun u => Complex.ofReal (W u.1)*g (move u)
  obtain ⟨hK,hUK,hφ,ha,hS,hLower⟩ :=
    manuscript_finite_central_compact_coefficient_rows d δ Φ W g hΦ hW hg hSupp hData
  obtain ⟨C,hC,hEst⟩ := manuscript_joint_compact_latitude_min_frequency_bound K U hK hUK
    (-7/8) (7/8) φ a hφ ha (1/64) (by norm_num) hS hLower N
  exact ⟨C,hC,fun s hs θ η hθ hη ho ν hν => hEst (s,θ,η) ⟨hs,hθ,hη,ho⟩ ν hν⟩

end TuranConvex
