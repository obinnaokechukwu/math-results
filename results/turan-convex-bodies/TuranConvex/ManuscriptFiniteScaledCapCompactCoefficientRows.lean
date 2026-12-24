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

/-- Exact compact rows on the scaled cap parameter carrier. The compact extension contains zero scale; the active subset only includes positive scales at most 2/3. No scalar oscillatory estimate is used here. -/
public theorem manuscript_finite_scaled_cap_compact_coefficient_rows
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
        (1/8:ℝ)≤|deriv (fun r : ℝ => Φ (s,θ,η,R,r)) w|) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let V := ℝ × E × E × ℝ × ℝ
    let A : Type := ℝ × E × E × ℝ
    let K : Set A := Icc (-δ) δ ×ˢ
      (closedBall (0:E) 1 ×ˢ (closedBall (0:E) 1 ×ˢ Icc (0:ℝ) (2/3)))
    let U : Set A := {u | |u.1|<δ ∧ ‖u.2.1‖=1 ∧ ‖u.2.2.1‖=1 ∧
      inner ℝ u.2.1 u.2.2.1=0 ∧ 0<u.2.2.2 ∧ u.2.2.2≤2/3}
    let rearrange : ℝ × A → V := fun u => (u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2,u.1)
    let rad : ℝ × A → ℝ × ℝ := fun u => (u.2.2.2.2,u.1)
    let φ : ℝ × A → ℝ := Φ ∘ rearrange
    let a : ℝ × A → ℂ := fun u => Complex.ofReal (W (rad u))*g (rearrange u)
    IsCompact K ∧ U⊆K ∧
      (∀ j : ℕ, ContDiff ℝ j φ) ∧ (∀ j : ℕ, ContDiff ℝ j a) ∧
      (∀ (u : A), u ∈ U → tsupport (fun w : ℝ => a (w,u))⊆Icc (1/2:ℝ) (9/8)) ∧
      (∀ (u : A), u ∈ U → ∀ (x : ℝ), x ∈ tsupport (fun w : ℝ => a (w,u)) →
        2*(1/256:ℝ)≤(manuscriptRealParamPartial φ (x,u))^2) := by
  intro E V A K U rearrange rad φ a
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc))
  have hUK : U⊆K := by
    intro u hu
    obtain ⟨hs,hθ,hη,_,hR,hR₂⟩ := hu
    exact ⟨⟨(abs_lt.mp hs).1.le,(abs_lt.mp hs).2.le⟩,
      mem_closedBall_zero_iff.mpr hθ.le,mem_closedBall_zero_iff.mpr hη.le,hR.le,hR₂⟩
  have hR (j : ℕ) : ContDiff ℝ j rearrange := by
    have hₛ : ContDiff ℝ j (fun u : ℝ × A => u.2.1) := contDiff_fst.comp contDiff_snd
    have hθ : ContDiff ℝ j (fun u : ℝ × A => u.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hη : ContDiff ℝ j (fun u : ℝ × A => u.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hR₀ : ContDiff ℝ j (fun u : ℝ × A => u.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact hₛ.prodMk (hθ.prodMk (hη.prodMk (hR₀.prodMk contDiff_fst)))
  have hRad (j : ℕ) : ContDiff ℝ j rad :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).prodMk contDiff_fst
  have hφ (j : ℕ) : ContDiff ℝ j φ := (hΦ j).comp (hR j)
  have ha (j : ℕ) : ContDiff ℝ j a :=
    (Complex.ofRealCLM.contDiff.comp ((hW j).comp (hRad j))).mul ((hg j).comp (hR j))
  have hS (u : A) (_ : u∈U) : tsupport (fun w : ℝ => a (w,u))⊆Icc (1/2:ℝ) (9/8) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply hSupp u.2.2.2
    apply subset_tsupport
    intro hz
    apply hx
    change Complex.ofReal (W (u.2.2.2,x))*g (rearrange (x,u))=0
    change W (u.2.2.2,x) = 0 at hz
    rw [hz,Complex.ofReal_zero,zero_mul]
  have hLower (u : A) (hu : u∈U) (x : ℝ) (hx : x∈tsupport (fun w : ℝ => a (w,u))) :
      2*(1/256:ℝ)≤(manuscriptRealParamPartial φ (x,u))^2 := by
    obtain ⟨hs,hθ,hη,ho,hR₀,hR₂⟩ := hu
    rw [manuscript_real_param_partial_eq_deriv _ _ _ ((hφ 1).differentiable one_ne_zero _)]
    have hD : (1/8:ℝ)≤|deriv (fun w : ℝ => φ (w,u)) x| :=
      hData u.1 hs u.2.1 u.2.2.1 hθ hη ho u.2.2.2 hR₀ hR₂ x
        (hS u ⟨hs,hθ,hη,ho,hR₀,hR₂⟩ hx)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) hD 2
    rw [sq_abs] at hh
    exact (show 2*(1/256:ℝ)≤(1/8:ℝ)^2 by norm_num).trans hh
  exact ⟨hK,hUK,hφ,ha,hS,hLower⟩

end TuranConvex
