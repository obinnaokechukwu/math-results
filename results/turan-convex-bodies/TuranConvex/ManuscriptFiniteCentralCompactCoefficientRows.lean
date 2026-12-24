module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TuranConvex.ManuscriptRealParamPartial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Compact central rows on the exact finite Euclidean parameter carrier. All inputs are supplied by the genuine physical central geometry. This theorem has no oscillation/Min implementation dependency. -/
public theorem manuscript_finite_central_compact_coefficient_rows
    (d : ℕ) (δ : ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ → ℝ)
    (W : ℝ → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin (d+1)) × EuclideanSpace ℝ (Fin (d+1)) × ℝ → ℂ)
    (hΦ : ∀ j : ℕ, ContDiff ℝ j Φ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hg : ∀ j : ℕ, ContDiff ℝ j g)
    (hSupp : tsupport W⊆Icc (-7/8:ℝ) (7/8))
    (hData : ∀ s : ℝ, |s|<δ → ∀ θ η : EuclideanSpace ℝ (Fin (d+1)),
      ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      ∀ y : ℝ, |y|≤7/8 → (1/4:ℝ)≤deriv (fun r : ℝ => Φ (s,θ,η,r)) y) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let V := ℝ × E × E × ℝ
    let Z : Type := ℝ × E × E
    let K : Set Z := Icc (-δ) δ ×ˢ (closedBall (0:E) 1 ×ˢ closedBall (0:E) 1)
    let U : Set Z := {u | |u.1|<δ ∧ ‖u.2.1‖=1 ∧ ‖u.2.2‖=1 ∧ inner ℝ u.2.1 u.2.2=0}
    let move : ℝ × Z → V := fun u => (u.2.1,u.2.2.1,u.2.2.2,u.1)
    let φ : ℝ × Z → ℝ := Φ ∘ move
    let a : ℝ × Z → ℂ := fun u => Complex.ofReal (W u.1)*g (move u)
    IsCompact K ∧ U⊆K ∧
      (∀ j : ℕ, ContDiff ℝ j φ) ∧ (∀ j : ℕ, ContDiff ℝ j a) ∧
      (∀ (u : Z), u ∈ U → tsupport (fun y : ℝ => a (y,u))⊆Icc (-7/8:ℝ) (7/8)) ∧
      (∀ (u : Z), u ∈ U → ∀ (x : ℝ), x ∈ tsupport (fun y : ℝ => a (y,u)) →
        2*(1/64:ℝ)≤(manuscriptRealParamPartial φ (x,u))^2) := by
  intro E V Z K U move φ a
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hUK : U⊆K := by
    intro u hu
    obtain ⟨hs,hθ,hη,_⟩ := hu
    exact ⟨⟨(abs_lt.mp hs).1.le,(abs_lt.mp hs).2.le⟩,
      mem_closedBall_zero_iff.mpr hθ.le,mem_closedBall_zero_iff.mpr hη.le⟩
  have hMove (j : ℕ) : ContDiff ℝ j move :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk contDiff_fst))
  have hφ (j : ℕ) : ContDiff ℝ j φ := (hΦ j).comp (hMove j)
  have ha (j : ℕ) : ContDiff ℝ j a :=
    (Complex.ofRealCLM.contDiff.comp ((hW j).comp contDiff_fst)).mul ((hg j).comp (hMove j))
  have hS (u : Z) (_ : u∈U) : tsupport (fun y : ℝ => a (y,u))⊆Icc (-7/8:ℝ) (7/8) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply hSupp
    apply subset_tsupport
    intro hz
    apply hx
    change Complex.ofReal (W x)*g (move (x,u))=0
    rw [hz,Complex.ofReal_zero,zero_mul]
  have hLower (u : Z) (hu : u∈U) (x : ℝ) (hx : x∈tsupport (fun y : ℝ => a (y,u))) :
      2*(1/64:ℝ)≤(manuscriptRealParamPartial φ (x,u))^2 := by
    obtain ⟨hs,hθ,hη,ho⟩ := hu
    rw [manuscript_real_param_partial_eq_deriv _ _ _ ((hφ 1).differentiable one_ne_zero _)]
    have hInt : (-7:ℝ)/8 ≤ x ∧ x ≤ (7:ℝ)/8 :=
      Set.mem_Icc.mp (hS u ⟨hs,hθ,hη,ho⟩ hx)
    have hLeft : -(7/8:ℝ) ≤ x := by
      calc
        -(7/8:ℝ) = (-7:ℝ)/8 := (neg_div _ _).symm
        _ ≤ x := hInt.1
    have hAbs : |x| ≤ (7/8:ℝ) := abs_le.mpr ⟨hLeft,hInt.2⟩
    have hD : (1/4:ℝ)≤deriv (fun y : ℝ => φ (y,u)) x :=
      hData u.1 hs u.2.1 u.2.2 hθ hη ho x hAbs
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hD 2
    exact (show 2*(1/64:ℝ)≤(1/4:ℝ)^2 by norm_num).trans hh
  exact ⟨hK,hUK,hφ,ha,hS,hLower⟩

end TuranConvex
