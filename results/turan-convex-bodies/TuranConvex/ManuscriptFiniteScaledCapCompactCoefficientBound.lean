module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptFiniteScaledCapCompactCoefficientRows
import TuranConvex.ManuscriptJointCompactLatitudeMinFrequencyBound
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory
open scoped ContDiff
namespace TuranConvex

/-- Exact geometry-independent scaled cap compact coefficient min bound, retaining positive scale and true fixed annular support. -/
public theorem manuscript_finite_scaled_cap_compact_coefficient_bound
    (d : ℕ) (δ : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ × ℝ → ℝ)
    (W : ℝ × ℝ → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ × ℝ → ℂ)
    (hΦ : ∀ j : ℕ, ContDiff ℝ j Φ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (hSupp : ∀ R : ℝ, tsupport (fun w : ℝ => W (R,w))⊆Icc (1/2:ℝ) (9/8))
    (hData : ∀ s : ℝ, |s|<δ → ∀ θ η : EuclideanSpace ℝ (Fin (d+1)),
      ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      ∀ R : ℝ, 0<R → R≤2/3 → ∀ w : ℝ, w ∈ Icc (1/2:ℝ) (9/8) →
        (1/8:ℝ)≤|deriv (fun r : ℝ => Φ (s,θ,η,R,r)) w| ) (N : ℕ) :
    ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : EuclideanSpace ℝ (Fin (d+1)),
      ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      ∀ R : ℝ, 0<R → R≤2/3 → ∀ ν : ℝ, ν≠0 →
      ‖∫ w : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
           Complex.ofReal (Φ (s,θ,η,R,w))) *
           (Complex.ofReal (W (R,w))*g (s,θ,η,R,w))‖ ≤ C*min 1 ((|ν|⁻¹)^N) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let A := ℝ × E × E × ℝ
  let K : Set A := Icc (-δ) δ ×ˢ
    (closedBall (0:E) 1 ×ˢ (closedBall (0:E) 1 ×ˢ Icc (0:ℝ) (2/3)))
  let U : Set A := {u | |u.1|<δ ∧ ‖u.2.1‖=1 ∧ ‖u.2.2.1‖=1 ∧
    inner ℝ u.2.1 u.2.2.1=0 ∧ 0<u.2.2.2 ∧ u.2.2.2≤2/3}
  let rearrange := fun u : ℝ × A => (u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2,u.1)
  let rad := fun u : ℝ × A => (u.2.2.2.2,u.1)
  let φ : ℝ × A → ℝ := Φ ∘ rearrange
  let a : ℝ × A → ℂ := fun u => Complex.ofReal (W (rad u))*g (rearrange u)
  obtain ⟨hK,hUK,hφ,ha,hS,hLower⟩ :=
    manuscript_finite_scaled_cap_compact_coefficient_rows d δ Φ W g hΦ hW hg hSupp hData
  obtain ⟨C,hC,hEst⟩ := manuscript_joint_compact_latitude_min_frequency_bound K U hK hUK
    (1/2) (9/8) φ a hφ ha (1/256) (by norm_num) hS hLower N
  exact ⟨C,hC,fun s hs θ η hθ hη ho R hR₀ hR₂ ν hν =>
    hEst (s,θ,η,R) ⟨hs,hθ,hη,ho,hR₀,hR₂⟩ ν hν⟩

end TuranConvex
