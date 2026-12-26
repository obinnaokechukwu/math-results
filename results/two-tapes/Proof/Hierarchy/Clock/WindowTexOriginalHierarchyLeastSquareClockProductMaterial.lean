module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The exact least-success integer square test bounds its
real length times sqrt(V). Abstracting the real sqrt away
from all dyadic/logarithm computation keeps the arithmetic
proof independent and small. -/
theorem texHierarchyLeastSquareClockProductMaterial (J V lambda : Nat)
    (Jlarge : 4≤J) (VleJ : V≤J)
    (lp : 1≤lambda) (good : J*J≤lambda*lambda*V)
    (minimal : ∀ k,1≤k → k<lambda → ¬(J*J≤k*k*V))
    (d : ℝ) (dp : 0<d) (dHalf : (V:ℝ)/2≤d) (dUpper : d≤(V:ℝ)):
    let s:=Real.sqrt (V:ℝ)
    let r:=Real.sqrt d
    r≤s ∧ s≤2*r ∧ s≤(J:ℝ) ∧ (J:ℝ)≤(lambda:ℝ)*s ∧
    (lambda:ℝ)*s≤(J:ℝ)+s:=by
  intro s r
  have sn : 0≤s:=Real.sqrt_nonneg _
  have rn : 0≤r:=Real.sqrt_nonneg _
  have sSq : s^2=(V:ℝ):=Real.sq_sqrt (by positivity)
  have rSq : r^2=d:=Real.sq_sqrt dp.le
  have rle : r≤s:=Real.sqrt_le_sqrt dUpper
  have sle : s≤2*r:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sSq]
    nlinarith
  have sJ : s≤(J:ℝ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sSq]
    have vj : (V:ℝ)≤(J:ℝ):=Nat.cast_le.mpr VleJ
    have Jr : (4:ℝ)≤(J:ℝ):=by exact_mod_cast Jlarge
    nlinarith
  have goodR : (J:ℝ)^2≤((lambda:ℝ)*s)^2:=by
    have g : (J:ℝ)*(J:ℝ)≤(lambda:ℝ)*(lambda:ℝ)*(V:ℝ):=by exact_mod_cast good
    calc
      _=(J:ℝ)*(J:ℝ):=by ring
      _≤(lambda:ℝ)*(lambda:ℝ)*(V:ℝ):=g
      _=((lambda:ℝ)*s)^2:=by rw [←sSq];ring
  have Jvs : (J:ℝ)≤(lambda:ℝ)*s:=le_of_sq_le_sq goodR (mul_nonneg (by positivity) sn)
  have lambdaUpper : (lambda:ℝ)*s≤(J:ℝ)+s:=by
    by_cases one : lambda=1
    · rw [one,Nat.cast_one,one_mul];linarith
    · have low : 1≤lambda-1:=by omega
      have prev : lambda-1<lambda:=by omega
      have ng := minimal (lambda-1) low prev
      have bad : (lambda-1)*(lambda-1)*V<J*J:=Nat.lt_of_not_ge ng
      have castBad : (((lambda-1:Nat):ℝ)*((lambda-1:Nat):ℝ)*(V:ℝ))<(J:ℝ)*(J:ℝ):=by exact_mod_cast bad
      have castSub : ((lambda-1:Nat):ℝ)+1=(lambda:ℝ):=by exact_mod_cast (Nat.sub_add_cancel (show 1≤lambda by omega))
      have sq : (((lambda-1:Nat):ℝ)*s)^2≤(J:ℝ)^2:=by
        rw [pow_two,pow_two]
        have eq : ((lambda-1:Nat):ℝ)*s*(((lambda-1:Nat):ℝ)*s)=((lambda-1:Nat):ℝ)*((lambda-1:Nat):ℝ)*s^2:=by ring
        rw [eq,sSq]
        exact castBad.le
      have order : ((lambda-1:Nat):ℝ)*s≤(J:ℝ):=le_of_sq_le_sq sq (by positivity)
      have extra : (lambda:ℝ)*s=((lambda-1:Nat):ℝ)*s+s:=by rw [←castSub];ring
      rw [extra];linarith
  exact ⟨rle,sle,sJ,Jvs,lambdaUpper⟩

end TwoTapes.Physical.Preparation
