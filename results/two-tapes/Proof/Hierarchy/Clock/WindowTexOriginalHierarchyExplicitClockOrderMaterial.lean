module
public import WindowTexOriginalHierarchyIntegerClockRealRateMaterial
public import WindowTexOriginalHierarchyIntegerLambdaPhysicalCostMaterial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyLeastSquareClockProductMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Exact shifted dyadic logarithm bounds, separate from real
square-root arithmetic to avoid a large mixed normalization. -/
theorem texHierarchyExplicitClockShiftedLogBoundsMaterial (n : Nat) (np : 0<n)
    (large : 4≤texHierarchyClockVMaterial n):
    let J:=texHierarchyClockJMaterial n
    let V:=texHierarchyClockVMaterial n
    let L:=originalPaperRealBaseTwoLog ((n:ℝ)+2)
    let d:=originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4))
    4≤J ∧ (J:ℝ)-1≤L ∧ L≤(J:ℝ)+1 ∧ (V:ℝ)-2≤d ∧ d≤(V:ℝ):=by
  intro J V L d
  have Jdef : J=1+n.log2:=rfl
  have Vdef : V=1+J.log2:=rfl
  have Jp : 0<J:=by rw [Jdef];omega
  have lowJ : (2:Nat)^(J-1)≤n:=by
    have e : J-1=n.log2:=by rw [Jdef];omega
    rw [e];exact (Nat.le_log2 (Nat.ne_of_gt np)).1 (Nat.le_refl _)
  have highJ : n<2^J:=(Nat.log2_lt (Nat.ne_of_gt np)).1 (by rw [Jdef];omega)
  have lowV : (2:Nat)^(V-1)≤J:=by
    have e : V-1=J.log2:=by rw [Vdef];omega
    rw [e];exact (Nat.le_log2 (Nat.ne_of_gt Jp)).1 (Nat.le_refl _)
  have highV : J<2^V:=(Nat.log2_lt (Nat.ne_of_gt Jp)).1 (by rw [Vdef];omega)
  have Jlarge : 4≤J:=by
    have h : (2:Nat)^2≤2^(V-1):=Nat.pow_le_pow_right (show 0<(2:Nat) from by decide) (by change 4≤V at large;omega)
    exact h.trans lowV
  obtain ⟨num,den⟩:=texHierarchyIntegerClockLogBoundsMaterial n np large
  have Lupper : L≤(J:ℝ)+1:=num
  have dLower : (V:ℝ)-2≤d:=den
  have lowerR : (2:ℝ)^(J-1)≤(n:ℝ)+2:=by
    have lb : (2:ℝ)^(J-1)≤(n:ℝ):=by exact_mod_cast lowJ
    linarith
  have Llower : (J:ℝ)-1≤L:=by
    have temp:=original_paper_base_two_log_mono (show 0<(2:ℝ)^(J-1) by positivity) lowerR
    rw [original_paper_base_two_log_pow] at temp
    have castJ : ((J-1:Nat):ℝ)+1=(J:ℝ):=by exact_mod_cast (Nat.sub_add_cancel (show 1≤J by omega))
    change _≤L at temp
    linarith
  have pow4 : (4:Nat)≤2^J:=by
    have h : (2:Nat)^2≤2^J:=Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
    exact h
  have upN : n+4≤(2:Nat)^(J+1):=by rw [Nat.pow_succ];omega
  have upR : (n:ℝ)+4≤(2:ℝ)^(J+1):=by exact_mod_cast upN
  have inner:=original_paper_base_two_log_mono (show 0<(n:ℝ)+4 by positivity) upR
  rw [original_paper_base_two_log_pow] at inner
  have top : (J:ℝ)+1≤(2:ℝ)^V:=by exact_mod_cast (Nat.succ_le_of_lt highV)
  have innerBound : originalPaperRealBaseTwoLog ((n:ℝ)+4)≤(2:ℝ)^V:=by
    have h : originalPaperRealBaseTwoLog ((n:ℝ)+4)≤(J:ℝ)+1:=by simpa only [Nat.cast_add,Nat.cast_one] using inner
    exact h.trans top
  have innerPos : 0<originalPaperRealBaseTwoLog ((n:ℝ)+4):=by
    have low : (2:ℝ)^1≤(n:ℝ)+4:=by
      have h : 0≤(n:ℝ):=by positivity
      norm_num
      linarith
    have log:=original_paper_base_two_log_mono (show 0<(2:ℝ)^1 by positivity) low
    rw [original_paper_base_two_log_pow] at log
    norm_num at log
    linarith
  have dUpper : d≤(V:ℝ):=by
    have log:=original_paper_base_two_log_mono innerPos innerBound
    rw [original_paper_base_two_log_pow] at log
    exact log
  exact ⟨Jlarge,Llower,Lupper,dLower,dUpper⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- The actual constructed integer clock is between constant
multiples of the exact shifted real-log square-root clock
of the manuscript. Bounds use the literal integer least
success predicate (minimality supplies the upper estimate). -/
theorem texHierarchyExplicitClockOrderMaterial (n : Nat) (np : 0<n)
    (large : 4≤texHierarchyClockVMaterial n):
    let h:=(n:ℝ)*originalPaperRealBaseTwoLog ((n:ℝ)+2)/
      Real.sqrt (originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4)))
    ((n*texHierarchyClockLambdaMaterial n:Nat):ℝ)≤4*h ∧
    h≤4*((n*texHierarchyClockLambdaMaterial n:Nat):ℝ):=by
  intro h
  let J:=texHierarchyClockJMaterial n
  let V:=texHierarchyClockVMaterial n
  let lambda:=texHierarchyClockLambdaMaterial n
  let L:=originalPaperRealBaseTwoLog ((n:ℝ)+2)
  let d:=originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4))
  obtain ⟨Jlarge,Llower,Lupper,dLower,dUpper⟩:=
    texHierarchyExplicitClockShiftedLogBoundsMaterial n np large
  have VleJ : V≤J:=(texHierarchyClockVLeJMaterial n).2
  have Vr : (4:ℝ)≤(V:ℝ):=by exact_mod_cast large
  have Jr : (4:ℝ)≤(J:ℝ):=by exact_mod_cast Jlarge
  have dHalf : (V:ℝ)/2≤d:=by linarith
  have dp : 0<d:=by linarith
  let s:=Real.sqrt (V:ℝ)
  let r:=Real.sqrt d
  have rp : 0<r:=Real.sqrt_pos.mpr dp
  obtain ⟨lp,_bound,good,minimal⟩:=texHierarchyClockLambdaExactMaterial n
  obtain ⟨rle,sle,sJ,Jvs,lambdaUpper⟩:=
    texHierarchyLeastSquareClockProductMaterial J V lambda Jlarge VleJ lp good minimal d dp dHalf dUpper
  have lower : L≤4*(lambda:ℝ)*r:=by
    calc
      L≤2*(J:ℝ):=by linarith
      _≤2*((lambda:ℝ)*s):=by linarith
      _≤2*((lambda:ℝ)*(2*r)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sle (by positivity)) (by positivity)
      _=4*(lambda:ℝ)*r:=by ring
  have upper : (lambda:ℝ)*r≤4*L:=by
    calc
      _≤(lambda:ℝ)*s:=mul_le_mul_of_nonneg_left rle (by positivity)
      _≤(J:ℝ)+s:=lambdaUpper
      _≤2*(J:ℝ):=by linarith
      _≤4*L:=by linarith
  rw [Nat.cast_mul]
  change (n:ℝ)*(lambda:ℝ)≤4*((n:ℝ)*L/r) ∧ (n:ℝ)*L/r≤4*((n:ℝ)*(lambda:ℝ))
  refine ⟨?_,?_⟩
  · have eq : 4*((n:ℝ)*L/r)=(4*((n:ℝ)*L))/r:=by ring
    rw [eq]
    apply (le_div_iff₀ rp).mpr
    have h:=mul_le_mul_of_nonneg_left upper (show 0≤(n:ℝ) by positivity)
    nlinarith
  · apply (div_le_iff₀ rp).mpr
    have h:=mul_le_mul_of_nonneg_left lower (show 0≤(n:ℝ) by positivity)
    nlinarith

end TwoTapes.Physical.Preparation
