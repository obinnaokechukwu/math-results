module

public import TuranConvex.ManuscriptPeriodicSupportVerticalEnvelopes
public import TuranConvex.ManuscriptPlanarAreaOfVerticalSlices
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory

namespace TuranConvex

/-- Actual periodic support-area identity. The body is the literal
intersection of every supporting half-plane; its support is exactly h.
Upper/lower arc slices and ordinary one-dimensional substitution supply
its area, and the periodic derivative of XY supplies the factor 1/2.
No assumed area formula, unrelated body, or unverified Green theorem. -/
public theorem manuscript_actual_periodic_support_area
    (h hp hpp : ℝ → ℝ)
    (hD : ∀ t : ℝ, HasDerivAt h (hp t) t)
    (hpD : ∀ t : ℝ, HasDerivAt hp (hpp t) t)
    (hppC : Continuous hpp)
    (hPer : Function.Periodic h (2*Real.pi))
    (hpPer : Function.Periodic hp (2*Real.pi))
    (hR : ∀ t : ℝ, 0<h t+hpp t) :
    let r := fun t : ℝ => h t+hpp t
    let _X := fun t : ℝ => h t*Real.cos t-hp t*Real.sin t
    let _Y := fun t : ℝ => h t*Real.sin t+hp t*Real.cos t
    let K := {z : ℝ×ℝ | ∀ φ : ℝ, z.1*Real.cos φ+z.2*Real.sin φ≤h φ}
    IsCompact K ∧ Convex ℝ K ∧
      (∀ φ : ℝ, sSup ((fun z : ℝ×ℝ => z.1*Real.cos φ+z.2*Real.sin φ) '' K)=h φ) ∧
      (volume : Measure (ℝ×ℝ)).real K =
        (1/2:ℝ)*(∫ t in (0:ℝ)..(2*Real.pi), h t*r t) := by
  intro r X Y K
  obtain ⟨hX,hY,hXP,hYP,hOwn,hSupport⟩ :=
    manuscript_periodic_support_normal_curve h hp hpp hD hpD hPer hpPer hR
  obtain ⟨hab,L,U,hLC,hUC,hUG,hLG,hBounds,hSlice⟩ :=
    manuscript_periodic_support_vertical_envelopes h hp hpp hD hpD hPer hpPer hR
  let a := X Real.pi
  let b := X 0
  have hKT (t : ℝ) : (X t,Y t)∈K := hSupport t
  have hClosed : IsClosed K := by
    have hEq : K=⋂ φ : ℝ,{z : ℝ×ℝ | z.1*Real.cos φ+z.2*Real.sin φ≤h φ} := by
      ext z
      simp only [K,Set.mem_ofPred_eq,mem_iInter]
    rw [hEq]
    exact isClosed_iInter (fun φ => isClosed_le
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
      continuous_const)
  have hCompact : IsCompact K := by
    have hSub : K⊆Icc a b ×ˢ Icc (-h (-Real.pi/2)) (h (Real.pi/2)) := by
      intro z hz
      have hx := ((hSlice z.1 z.2).mp hz).1
      have hY₁ := hz (-Real.pi/2)
      have hY₂ := hz (Real.pi/2)
      have hN : (-Real.pi:ℝ)/2=-(Real.pi/2) := by ring
      have hCos : Real.cos (-Real.pi/2)=0 := by
        rw [hN,Real.cos_neg,Real.cos_pi_div_two]
      have hSin : Real.sin (-Real.pi/2)= -1 := by
        rw [hN,Real.sin_neg,Real.sin_pi_div_two]
      rw [hCos,hSin,mul_zero,mul_neg_one,zero_add] at hY₁
      rw [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_add] at hY₂
      exact ⟨hx,⟨by linarith only [hY₁],hY₂⟩⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hClosed hSub
  have hConv : Convex ℝ K := by
    intro z hz w hw c d hc hd hcd φ
    change (c*z.1+d*w.1)*Real.cos φ+(c*z.2+d*w.2)*Real.sin φ≤h φ
    calc
      _ = c*(z.1*Real.cos φ+z.2*Real.sin φ)+d*(w.1*Real.cos φ+w.2*Real.sin φ) := by ring
      _≤c*h φ+d*h φ := add_le_add (mul_le_mul_of_nonneg_left (hz φ) hc)
        (mul_le_mul_of_nonneg_left (hw φ) hd)
      _=h φ := by rw [←add_mul,hcd,one_mul]
  have hSup (φ : ℝ) : sSup ((fun z : ℝ×ℝ => z.1*Real.cos φ+z.2*Real.sin φ) '' K)=h φ := by
    have hAt : h φ∈(fun z : ℝ×ℝ => z.1*Real.cos φ+z.2*Real.sin φ) '' K :=
      ⟨(X φ,Y φ),hKT φ,hOwn φ⟩
    have hBound : BddAbove ((fun z : ℝ×ℝ => z.1*Real.cos φ+z.2*Real.sin φ) '' K) :=
      ⟨h φ,by rintro _ ⟨z,hz,rfl⟩; exact hz φ⟩
    exact le_antisymm
      (csSup_le ⟨h φ,hAt⟩ (by rintro _ ⟨z,hz,rfl⟩; exact hz φ))
      (le_csSup hBound hAt)
  refine ⟨hCompact,hConv,hSup,?_⟩
  have hArea := manuscript_planar_area_of_vertical_slices K a b hab L U hLC hUC hBounds hSlice
  have hhD : Differentiable ℝ h := fun t => (hD t).differentiableAt
  have hXD : Differentiable ℝ X := fun t => (hX t).differentiableAt
  have hYD : Differentiable ℝ Y := fun t => (hY t).differentiableAt
  have hhC : Continuous h := hhD.continuous
  have hXC : Continuous X := hXD.continuous
  have hYC : Continuous Y := hYD.continuous
  have hrC : Continuous r := by
    change Continuous (fun t => h t+hpp t)
    apply (hhC.add hppC).congr
    intro t
    rw [Pi.add_apply]
  let D := fun t : ℝ => -(r t*Real.sin t)
  let g := fun t : ℝ => Y t*D t
  let g₂ := fun t : ℝ => X t*(r t*Real.cos t)
  have hMulS : Continuous (fun t : ℝ => r t*Real.sin t) := by
    apply (hrC.mul Real.continuous_sin).congr
    intro t
    rw [Pi.mul_apply]
  have hMulC : Continuous (fun t : ℝ => r t*Real.cos t) := by
    apply (hrC.mul Real.continuous_cos).congr
    intro t
    rw [Pi.mul_apply]
  have hDC : Continuous D := by
    change Continuous (fun t : ℝ => -(r t*Real.sin t))
    exact hMulS.neg
  have hg : Continuous g := by
    change Continuous (fun t : ℝ => Y t*D t)
    apply (hYC.mul hDC).congr
    intro t
    rw [Pi.mul_apply]
  have hg₂ : Continuous g₂ := by
    change Continuous (fun t : ℝ => X t*(r t*Real.cos t))
    apply (hXC.mul hMulC).congr
    intro t
    rw [Pi.mul_apply]
  have hπ : Real.pi≤2*Real.pi := by linarith only [Real.pi_pos]
  have hXp : X (2*Real.pi)=b := by simpa only [b,zero_add] using hXP 0
  have hYp : Y (2*Real.pi)=Y 0 := by simpa only [zero_add] using hYP 0
  have hUp : (∫ t in (0:ℝ)..Real.pi,g t)=∫ x in b..a,U x := by
    calc
      _ = ∫ t in (0:ℝ)..Real.pi,(U ∘ X) t*D t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le Real.pi_pos.le] at ht
        change Y t*D t=U (X t)*D t
        rw [hUG t ht]
      _ = _ := intervalIntegral.integral_comp_mul_deriv
        (fun t _ => hX t) hDC.continuousOn hUC
  have hLo : (∫ t in Real.pi..(2*Real.pi),g t)=∫ x in a..b,L x := by
    calc
      _ = ∫ t in Real.pi..(2*Real.pi),(L ∘ X) t*D t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hπ] at ht
        change Y t*D t=L (X t)*D t
        rw [hLG t ht]
      _ = ∫ x in X Real.pi..X (2*Real.pi),L x :=
        intervalIntegral.integral_comp_mul_deriv (fun t _ => hX t) hDC.continuousOn hLC
      _ = _ := by rw [hXp]
  have hUp' : (∫ t in (0:ℝ)..Real.pi,g t)= -(∫ x in a..b,U x) :=
    hUp.trans (intervalIntegral.integral_symm a b)
  have hJoin := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (0:ℝ) Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2*Real.pi))
  have hArea' : (volume : Measure (ℝ×ℝ)).real K= -(∫ t in (0:ℝ)..(2*Real.pi),g t) := by
    calc
      _ = (∫ x in a..b,U x)-(∫ x in a..b,L x) := by
        rw [hArea,intervalIntegral.integral_sub (hUC.intervalIntegrable _ _) (hLC.intervalIntegrable _ _)]
      _ = -((∫ t in (0:ℝ)..Real.pi,g t)+(∫ t in Real.pi..(2*Real.pi),g t)) := by
        rw [hUp',hLo]
        ring
      _ = _ := congrArg Neg.neg hJoin
  have hProd (t : ℝ) : HasDerivAt (fun t => X t*Y t) (g t+g₂ t) t := by
    convert (hX t).mul (hY t) using 1
    dsimp only [g,g₂,D]
    ring
  have hCG : Continuous (fun t : ℝ => g t+g₂ t) := by
    apply (hg.add hg₂).congr
    intro t
    rw [Pi.add_apply]
  have hInt0 : (∫ t in (0:ℝ)..(2*Real.pi),g t+g₂ t)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hProd t)
      (hCG.intervalIntegrable _ _),hXp,hYp]
    change X 0*Y 0-X 0*Y 0=0
    exact sub_self _
  have hSum : (∫ t in (0:ℝ)..(2*Real.pi),g t)+(∫ t in (0:ℝ)..(2*Real.pi),g₂ t)=0 := by
    rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hg₂.intervalIntegrable _ _)]
    exact hInt0
  have hDet (t : ℝ) : g₂ t-g t=h t*r t := by
    calc
      _ = (X t*Real.cos t+Y t*Real.sin t)*r t := by dsimp only [g₂,g,D]; ring
      _ = _ := by rw [hOwn]
  calc
    _ = -(∫ t in (0:ℝ)..(2*Real.pi),g t) := hArea'
    _ = (1/2:ℝ)*((∫ t in (0:ℝ)..(2*Real.pi),g₂ t)-(∫ t in (0:ℝ)..(2*Real.pi),g t)) := by
      linarith only [hSum]
    _ = (1/2:ℝ)*(∫ t in (0:ℝ)..(2*Real.pi),g₂ t-g t) := by
      rw [intervalIntegral.integral_sub (hg₂.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      exact hDet t

end TuranConvex
