module

public import TuranConvex.ManuscriptPeriodicSupportNormalCurve
public import TuranConvex.ManuscriptCompactArcContinuousHeight
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Metric
open scoped Topology

namespace TuranConvex

/-- The actual periodic support body is exactly the region between
the upper and lower normal arcs, as literal vertical slices. At the
horizontal endpoint normals the support-contact derivative gives the
unique height; no regularity or boundary-covering assumption is added. -/
public theorem manuscript_periodic_support_vertical_envelopes
    (h hp hpp : ℝ → ℝ)
    (hD : ∀ t : ℝ, HasDerivAt h (hp t) t)
    (hpD : ∀ t : ℝ, HasDerivAt hp (hpp t) t)
    (hPer : Function.Periodic h (2*Real.pi))
    (hpPer : Function.Periodic hp (2*Real.pi))
    (hR : ∀ t : ℝ, 0<h t+hpp t) :
    let X := fun t : ℝ => h t*Real.cos t-hp t*Real.sin t
    let Y := fun t : ℝ => h t*Real.sin t+hp t*Real.cos t
    let K := {z : ℝ×ℝ | ∀ φ : ℝ, z.1*Real.cos φ+z.2*Real.sin φ≤h φ}
    let a := X Real.pi
    let b := X 0
    a≤b ∧ ∃ L U : ℝ → ℝ, Continuous L ∧ Continuous U ∧
      (∀ t∈Icc (0:ℝ) Real.pi, U (X t)=Y t) ∧
      (∀ t∈Icc Real.pi (2*Real.pi), L (X t)=Y t) ∧
      (∀ x∈Icc a b, L x≤U x) ∧
      (∀ x y : ℝ, (x,y)∈K ↔ x∈Icc a b ∧ L x≤y ∧ y≤U x) := by
  intro X Y K a b
  obtain ⟨hX,hY,hXP,_,hOwn,hSupport⟩ :=
    manuscript_periodic_support_normal_curve h hp hpp hD hpD hPer hpPer hR
  have hKT (t : ℝ) : (X t,Y t)∈K := hSupport t
  have hXD : Differentiable ℝ X := fun t => (hX t).differentiableAt
  have hYD : Differentiable ℝ Y := fun t => (hY t).differentiableAt
  have hXC : Continuous X := hXD.continuous
  have hYC : Continuous Y := hYD.continuous
  have hNegSin (t : ℝ) (ht : t∈Icc Real.pi (2*Real.pi)) : Real.sin t≤0 := by
    have H := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0≤t-Real.pi by linarith only [ht.1])
      (show t-Real.pi≤Real.pi by linarith only [ht.2])
    rw [Real.sin_sub_pi] at H
    exact neg_nonneg.mp H
  have hAnti : StrictAntiOn X (Icc (0:ℝ) Real.pi) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hXC.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hX t).deriv]
    exact neg_lt_zero.mpr (mul_pos (hR t) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
  have hMono : StrictMonoOn X (Icc Real.pi (2*Real.pi)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hXC.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have H := Real.sin_pos_of_pos_of_lt_pi
      (show 0<t-Real.pi by linarith only [ht.1])
      (show t-Real.pi<Real.pi by linarith only [ht.2])
    rw [Real.sin_sub_pi] at H
    rw [(hX t).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hR t) (neg_pos.mp H))
  have hAB : a≤b := hAnti.antitoneOn (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) Real.pi_pos.le
  have hXp : X (2*Real.pi)=X 0 := by simpa only [zero_add] using hXP 0
  have hπ : Real.pi≤2*Real.pi := by linarith only [Real.pi_pos]
  have hUpperImage : X '' Icc (0:ℝ) Real.pi=Icc a b := by
    apply subset_antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨hAnti.antitoneOn ht (right_mem_Icc.mpr Real.pi_pos.le) ht.2,
        hAnti.antitoneOn (left_mem_Icc.mpr Real.pi_pos.le) ht ht.1⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hXC.continuousOn
  have hLowerImage : X '' Icc Real.pi (2*Real.pi)=Icc a b := by
    have heq : X '' Icc Real.pi (2*Real.pi)=Icc (X Real.pi) (X (2*Real.pi)) := by
      apply subset_antisymm
      · rintro _ ⟨t,ht,rfl⟩
        exact ⟨hMono.monotoneOn (left_mem_Icc.mpr hπ) ht ht.1,
          hMono.monotoneOn ht (right_mem_Icc.mpr hπ) ht.2⟩
      · exact intermediate_value_Icc hπ hXC.continuousOn
    rw [hXp] at heq
    exact heq
  obtain ⟨U,hUC,hUG,hUP⟩ := manuscript_compact_arc_continuous_height
    0 Real.pi a b hAB X Y hXC.continuousOn hYC.continuousOn hAnti.injOn hUpperImage
  obtain ⟨L,hLC,hLG,hLP⟩ := manuscript_compact_arc_continuous_height
    Real.pi (2*Real.pi) a b hAB X Y hXC.continuousOn hYC.continuousOn hMono.injOn hLowerImage
  have hUMem (x : ℝ) (hx : x∈Icc a b) : (x,U x)∈K := by
    obtain ⟨t,ht,htx,hYt⟩ := hUP x hx
    rw [hYt,← htx]
    exact hKT t
  have hLMem (x : ℝ) (hx : x∈Icc a b) : (x,L x)∈K := by
    obtain ⟨t,ht,htx,hYt⟩ := hLP x hx
    rw [hYt,← htx]
    exact hKT t
  have hContact (x y t : ℝ) (hz : (x,y)∈K)
      (heq : x*Real.cos t+y*Real.sin t=h t) :
      hp t+x*Real.sin t-y*Real.cos t=0 := by
    let f := fun v : ℝ => h v-(x*Real.cos v+y*Real.sin v)
    have hMin : IsLocalMin f t := Filter.Eventually.of_forall (fun v => by
      change h t-(x*Real.cos t+y*Real.sin t)≤h v-(x*Real.cos v+y*Real.sin v)
      rw [heq,sub_self]
      exact sub_nonneg.mpr (hz v))
    have hDer :
        HasDerivAt f (hp t-(x*(-Real.sin t)+y*Real.cos t)) t :=
      (hD t).sub (((Real.hasDerivAt_cos t).const_mul x).add
        ((Real.hasDerivAt_sin t).const_mul y))
    have H := hMin.hasDerivAt_eq_zero hDer
    linarith only [H]
  have hHorizontal (t y : ℝ) (hz : (X t,y)∈K) (hs : Real.sin t=0) : y=Y t := by
    have hE : X t*Real.cos t+y*Real.sin t=h t := by
      have own : X t*Real.cos t+Y t*Real.sin t=h t := hOwn t
      rw [hs,mul_zero,add_zero] at own ⊢
      exact own
    have H₁ := hContact (X t) y t hz hE
    have H₂ := hContact (X t) (Y t) t (hKT t) (hOwn t)
    have hC : Real.cos t≠0 := by
      intro hc
      have H := Real.sin_sq_add_cos_sq t
      rw [hs,hc] at H
      norm_num at H
    exact mul_right_cancel₀ hC (by linarith only [H₁,H₂])
  have hTop (x y : ℝ) (hx : x∈Icc a b) (hz : (x,y)∈K) : y≤U x := by
    obtain ⟨t,ht,htx,hYt⟩ := hUP x hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    rw [hYt]
    by_cases hSin : Real.sin t=0
    · have hz' : (X t,y)∈K := by simpa only [htx] using hz
      exact (hHorizontal t y hz' hSin).le
    · have hpS : 0<Real.sin t := lt_of_le_of_ne hs (Ne.symm hSin)
      have hi := hz t
      change x*Real.cos t+y*Real.sin t≤h t at hi
      rw [← htx] at hi
      have own : X t*Real.cos t+Y t*Real.sin t=h t := hOwn t
      by_contra hn
      have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hpS
      linarith only [hi,own,hh]
  have hBottom (x y : ℝ) (hx : x∈Icc a b) (hz : (x,y)∈K) : L x≤y := by
    obtain ⟨t,ht,htx,hYt⟩ := hLP x hx
    have hs := hNegSin t ht
    rw [hYt]
    by_cases hSin : Real.sin t=0
    · have hz' : (X t,y)∈K := by simpa only [htx] using hz
      exact (hHorizontal t y hz' hSin).symm.le
    · have hnS : Real.sin t<0 := lt_of_le_of_ne hs hSin
      have hi := hz t
      change x*Real.cos t+y*Real.sin t≤h t at hi
      rw [← htx] at hi
      have own : X t*Real.cos t+Y t*Real.sin t=h t := hOwn t
      by_contra hn
      have hh := mul_lt_mul_of_neg_right (lt_of_not_ge hn) hnS
      linarith only [hi,own,hh]
  have hBounds (x : ℝ) (hx : x∈Icc a b) : L x≤U x := hTop x (L x) hx (hLMem x hx)
  have hA : -a=h Real.pi := by
    have own : a*Real.cos Real.pi+Y Real.pi*Real.sin Real.pi=h Real.pi := hOwn Real.pi
    rw [Real.cos_pi,Real.sin_pi,mul_neg_one,mul_zero,add_zero] at own
    exact own
  have hB : b=h 0 := by
    have own : b*Real.cos 0+Y 0*Real.sin 0=h 0 := hOwn 0
    rw [Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero] at own
    exact own
  refine ⟨hAB,L,U,hLC,hUC,hUG,hLG,hBounds,?_⟩
  intro x y
  constructor
  · intro hz
    have hL := hz Real.pi
    have hU := hz 0
    change x*Real.cos Real.pi+y*Real.sin Real.pi≤h Real.pi at hL
    change x*Real.cos 0+y*Real.sin 0≤h 0 at hU
    rw [Real.cos_pi,Real.sin_pi,mul_neg_one,mul_zero,add_zero,← hA] at hL
    rw [Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero,← hB] at hU
    have hx : x∈Icc a b := ⟨by linarith only [hL],hU⟩
    exact ⟨hx,hBottom x y hx hz,hTop x y hx hz⟩
  · rintro ⟨hx,hlo,hhi⟩
    intro φ
    by_cases hs : 0≤Real.sin φ
    · have hu := hUMem x hx φ
      change x*Real.cos φ+U x*Real.sin φ≤h φ at hu
      change x*Real.cos φ+y*Real.sin φ≤h φ
      exact (add_le_add (le_refl (x*Real.cos φ)) (mul_le_mul_of_nonneg_right hhi hs)).trans hu
    · have hl := hLMem x hx φ
      change x*Real.cos φ+L x*Real.sin φ≤h φ at hl
      change x*Real.cos φ+y*Real.sin φ≤h φ
      exact (add_le_add (le_refl (x*Real.cos φ)) (mul_le_mul_of_nonpos_right hlo (le_of_not_ge hs))).trans hl

end TuranConvex
