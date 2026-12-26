module
public import SharpSparseBases.FiniteFiftyConclusions
public import SharpSparseBases.UnweightedMomentAssembly
/-! # Specialization of actual marked moment assembly to finite-50 D=1. -/
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
universe u
variable {X A Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A]

omit [DecidableEq Y] [Nonempty Y] in
/-- Source parameters in the actual two-factor case, with no extra partial
coincidences (D=1). -/
theorem finite50_moment_of_pairs (T : SolvedTable X A EmptyMiddle Y)
    (L : ℝ) (hL : 250≤L)
    (hX : (Fintype.card X:ℝ)=exp L) (hY : (Fintype.card Y:ℝ)=exp L)
    (hrlo : exp (L/2)/L<(Fintype.card A:ℝ))
    (hrhi : (Fintype.card A:ℝ)≤exp (L/2))
    (hbad : ∀ x, ((Finset.univ.filter fun y : X => y≠x ∧
      HParam L (Fintype.card A)<overlapTotal T x y).card)<SParam L)
    (a : A)
    (hord : ∀ x y, x≠y → overlapTotal T x y≤HParam L (Fintype.card A) →
      uniformMean (fun s : UnweightedSample EmptyMiddle Y (bParam L (Fintype.card A)) =>
        rowMarkedCount (k:=kParam L) T x a s*rowMarkedCount (k:=kParam L) T y a s) ≤
        (rowWitnessMean A Y 0 (bParam L (Fintype.card A)) (kParam L))^2*
        exp (tauParam L (Fintype.card A)*(thetaParam L (Fintype.card A))^2*HParam L (Fintype.card A))*
        (1+tauParam L (Fintype.card A)*thetaParam L (Fintype.card A)*markedLeftOverlap T x y a)*
        (1+tauParam L (Fintype.card A)*thetaParam L (Fintype.card A)*markedRightOverlap T x y a))
    (hdiag : ∀ x, uniformMean (fun s : UnweightedSample EmptyMiddle Y (bParam L (Fintype.card A)) =>
        (rowMarkedCount (k:=kParam L) T x a s)^2) ≤
        rowWitnessMean A Y 0 (bParam L (Fintype.card A)) (kParam L)*MParam L (Fintype.card A)) :
    uniformMean (fun s : UnweightedSample EmptyMiddle Y (bParam L (Fintype.card A)) =>
      (totalMarkedCount (k:=kParam L) T a s)^2)≤
      momentCParam L (Fintype.card A)*(muParam L (Fintype.card A))^2 := by
  classical
  let r := Fintype.card A
  let k := kParam L
  let b := bParam L r
  let ν := rowWitnessMean A Y 0 b k
  have hmu : 0<muParam L r := (exp_pos _).trans_le (mu_parameter_bound hL hrlo hrhi)
  have he : (Fintype.card X:ℝ)*ν=muParam L r := by
    unfold ν rowWitnessMean muParam
    rw [hX,hY]
    simp only [b,k,r,Nat.zero_add,pow_one]
    ring
  have hν : 0<ν := by
    have hpos : 0<(Fintype.card X:ℝ)*ν := he ▸ hmu
    exact pos_of_mul_pos_right hpos (by positivity)
  have hτ : 0≤tauParam L r := by unfold tauParam; positivity
  have hθ : 0≤thetaParam L r := by unfold thetaParam; positivity
  have hM : 0≤MParam L r := by unfold MParam; positivity
  have hh := markedSecondMoment_of_pairs (b:=b) (k:=k) T a
    (tauParam L r) (thetaParam L r) 1 (MParam L r) (HParam L r) (SParam L)
    hτ hθ (by norm_num) hM hν hbad (by simpa only [mul_one] using hord) (by simpa only [mul_one] using hdiag)
  change _≤_ at hh
  rw [show (Fintype.card X:ℝ)*rowWitnessMean A Y 0 b k=muParam L r from he] at hh
  rw [hX] at hh
  unfold momentCParam
  convert hh using 1
  clear hh
  rw [one_mul]

end FiniteFifty
end SharpSparseBases
