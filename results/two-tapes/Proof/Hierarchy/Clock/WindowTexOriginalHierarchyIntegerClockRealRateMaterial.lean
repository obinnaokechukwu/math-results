module
public import WindowTexOriginalHierarchyIntegerLambdaSelectorMaterial
public import WindowTexOriginalHierarchyLittleOClockMarginMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Exact elementary dyadic comparisons of the two integer
bit lengths with the manuscript's actual shifted real logs.
No real logarithm is evaluated by the physical machine. -/
theorem texHierarchyIntegerClockLogBoundsMaterial (n : Nat) (np : 0<n)
    (large : 4≤texHierarchyClockVMaterial n):
    let J:=texHierarchyClockJMaterial n
    let V:=texHierarchyClockVMaterial n
    originalPaperRealBaseTwoLog ((n:ℝ)+2)≤(J:ℝ)+1 ∧
    (V:ℝ)-2≤originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4)):=by
  intro J V
  have ne : n≠0:=Nat.ne_of_gt np
  have Jdef : J=1+n.log2:=rfl
  have Vdef : V=1+J.log2:=rfl
  have Jp : 0<J:=by rw [Jdef];omega
  have low : 2^(J-1)≤n:=by
    have ex : J-1=n.log2:=by rw [Jdef];omega
    rw [ex]
    exact (Nat.le_log2 ne).1 (Nat.le_refl _)
  have high : n<2^J:=by
    exact (Nat.log2_lt ne).1 (by rw [Jdef];omega)
  have power : 2≤(2:Nat)^J:=by
    have j : 1≤J:=Jp
    exact Nat.pow_le_pow_right (show 0<(2:Nat) from by decide) j
  have up : n+2≤(2:Nat)^(J+1):=by rw [Nat.pow_succ];omega
  have upR : (n:ℝ)+2≤(2:ℝ)^(J+1):=by exact_mod_cast up
  have num:=original_paper_base_two_log_mono (show 0<(n:ℝ)+2 by positivity) upR
  rw [original_paper_base_two_log_pow] at num
  have lowerR : (2:ℝ)^(J-1)≤(n:ℝ)+4:=by
    have h : (2:ℝ)^(J-1)≤(n:ℝ):=by exact_mod_cast low
    linarith
  have logLow:=original_paper_base_two_log_mono (show 0<(2:ℝ)^(J-1) by positivity) lowerR
  rw [original_paper_base_two_log_pow] at logLow
  have Vlarge : 4≤V:=large
  have logJ : 2^(V-1)≤J:=by
    have exponent : V-1=J.log2:=by rw [Vdef];omega
    rw [exponent];exact (Nat.le_log2 (Nat.ne_of_gt Jp)).1 (Nat.le_refl _)
  have powEq : (2:Nat)^(V-1)=2^(V-2)*2:=by
    have e : V-1=(V-2)+1:=by omega
    rw [e,Nat.pow_succ]
  have smallPow : 1≤(2:Nat)^(V-2):=Nat.one_le_pow _ _ (by decide)
  have oneLess : (2:Nat)^(V-2)≤J-1:=by rw [powEq] at logJ;omega
  have lowerLog : (2:ℝ)^(V-2)≤originalPaperRealBaseTwoLog ((n:ℝ)+4):=by
    have p : (2:ℝ)^(V-2)≤((J-1:Nat):ℝ):=by exact_mod_cast oneLess
    exact p.trans logLow
  have denom:=original_paper_base_two_log_mono (show 0<(2:ℝ)^(V-2) by positivity) lowerLog
  rw [original_paper_base_two_log_pow] at denom
  have castV : ((V-2:Nat):ℝ)=(V:ℝ)-2:=by
    have equality : ((V-2:Nat):ℝ)+2=(V:ℝ):=by exact_mod_cast (Nat.sub_add_cancel (show 2≤V by omega))
    linarith
  rw [castV] at denom
  refine ⟨?_,denom⟩
  simpa only [Nat.cast_add,Nat.cast_one] using num

/-- The actual integer selector's minimal success inequality
gives the lower clock growth required for little-o extraction.
For any sufficiently large second bit length, the exact
manuscript real rate is at most epsilon times actual nλ. -/
theorem texHierarchyIntegerClockRateMarginMaterial (ε : ℝ) (ep : 0<ε) (n : Nat) (np : 0<n)
    (large : 4≤texHierarchyClockVMaterial n)
    (small : 1≤(ε/4)^2*(texHierarchyClockVMaterial n:ℝ)):
    originalPaperRealRoundRate (n:ℝ)≤ε*(n*texHierarchyClockLambdaMaterial n:Nat):=by
  let J:=texHierarchyClockJMaterial n
  let V:=texHierarchyClockVMaterial n
  let lambda:=texHierarchyClockLambdaMaterial n
  obtain ⟨lambdaPos,_upper,good,_minimal⟩:=texHierarchyClockLambdaExactMaterial n
  have jOne : 1≤J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have vFour : (4:ℝ)≤(V:ℝ):=by exact_mod_cast large
  have jNonneg : 0≤(J:ℝ):=by positivity
  have lambdaNonneg : 0≤(lambda:ℝ):=by positivity
  have vPositive : 0<(V:ℝ):=by linarith
  have gR : (J:ℝ)*(J:ℝ)≤(lambda:ℝ)*(lambda:ℝ)*(V:ℝ):=by
    change J*J≤lambda*lambda*V at good
    exact_mod_cast good
  have mulV : (V:ℝ)≤(ε/4)^2*(V:ℝ)^2:=by
    have h:=mul_le_mul_of_nonneg_right small vPositive.le
    nlinarith
  have mulLambda : (lambda:ℝ)*(lambda:ℝ)*(V:ℝ)≤((ε/4)*(lambda:ℝ)*(V:ℝ))^2:=by
    have h:=mul_le_mul_of_nonneg_left mulV (mul_nonneg lambdaNonneg lambdaNonneg)
    nlinarith
  have jSmall : (J:ℝ)≤(ε/4)*(lambda:ℝ)*(V:ℝ):=by
    have squares := gR.trans mulLambda
    have rhsNonneg : 0≤(ε/4)*(lambda:ℝ)*(V:ℝ):=by positivity
    exact le_of_sq_le_sq (by simpa only [pow_two] using squares) rhsNonneg
  obtain ⟨num,denom⟩:=texHierarchyIntegerClockLogBoundsMaterial n np large
  let d:=originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4))
  have dh : (V:ℝ)/2≤d:=by dsimp [d];change (V:ℝ)-2≤_ at denom;linarith
  have dp : 0<d:=by linarith
  have jR : (1:ℝ)≤(J:ℝ):=by exact_mod_cast jOne
  have numerator : originalPaperRealBaseTwoLog ((n:ℝ)+2)≤2*(J:ℝ):=by change _≤(J:ℝ)+1 at num;linarith
  have nNonneg : 0≤(n:ℝ):=by positivity
  have rhsNonneg : 0≤ε*(n:ℝ)*(lambda:ℝ):=by positivity
  rw [original_paper_real_round_rate_unfold]
  change (n:ℝ)*originalPaperRealBaseTwoLog ((n:ℝ)+2)/d≤_
  rw [Nat.cast_mul]
  apply (div_le_iff₀ dp).mpr
  calc
    _≤(n:ℝ)*(2*(J:ℝ)):=mul_le_mul_of_nonneg_left numerator nNonneg
    _≤(n:ℝ)*(2*((ε/4)*(lambda:ℝ)*(V:ℝ))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left jSmall (by linarith)) nNonneg
    _=ε*(n:ℝ)*(lambda:ℝ)*((V:ℝ)/2):=by ring
    _≤ε*(n:ℝ)*(lambda:ℝ)*d:=mul_le_mul_of_nonneg_left dh rhsNonneg
    _=ε*((n:ℝ)*(lambda:ℝ))*d:=by ring

end TwoTapes.Physical.Preparation
