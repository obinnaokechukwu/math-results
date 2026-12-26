module
public import WindowTexOriginalHierarchyIntegerLambdaPhysicalCostMaterial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalWholeClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The fourth-power short-integer search charge is eventually
absorbed by the exponential lower bound of an integer binary
length. This explicit estimate avoids an unformalized claim
that an arbitrary polynomial in log n is O(n). -/
theorem texHierarchyFourthPowerDoublingMaterial (j : Nat) (room : 8≤j):
    (j+1)^4≤2*j^4 :=by
  have one : 1≤j:=by omega
  have j2 : j≤j*j:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left j one)
  have j2pos : 1≤j*j:=by omega
  have three : 8*(j*j*j)≤j*j*j*j:=by
    calc
      _=(j*j*j)*8:=Nat.mul_comm _ _
      _≤_:=Nat.mul_le_mul_left (j*j*j) room
  have small : 8*(j*j)≤j*j*j:=by
    calc
      _=(j*j)*8:=Nat.mul_comm _ _
      _≤_:=Nat.mul_le_mul_left (j*j) room
  have expansion : (j+1)^4=j*j*j*j+4*(j*j*j)+6*(j*j)+4*j+1:=by ring
  have power : j^4=j*j*j*j:=by ring
  rw [expansion,power]
  omega

theorem texHierarchyFourthPowerExponentialMaterial (j : Nat):j^4≤4096*2^j :=by
  induction j with
  | zero=>decide
  | succ j ih=>
    by_cases room : 8≤j
    · have ratio:=texHierarchyFourthPowerDoublingMaterial j room
      calc
        (j+1)^4≤2*j^4:=ratio
        _≤2*(4096*2^j):=Nat.mul_le_mul_left 2 ih
        _=4096*2^(j+1):=by rw [Nat.pow_succ];ring
    · have bound : j+1≤8:=by omega
      have power : (j+1)^4≤8^4:=Nat.pow_le_pow_left bound 4
      have positive : 1≤2^(j+1):=Nat.one_le_pow _ _ (by decide)
      have exactPower : (8:Nat)^4=4096:=by decide
      rw [exactPower] at power
      calc
        (j+1)^4≤4096:=power
        _≤4096*2^(j+1):=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left 4096 positive)

/-- The exact fourth-power short-integer search bound is at most
an explicit fixed constant times n for every positive n. -/
theorem texHierarchyClockJFourthLeLinearMaterial (n : Nat) (positive : 0<n):
    (texHierarchyClockJMaterial n)^4≤8192*n :=by
  let J:=texHierarchyClockJMaterial n
  have ne : n≠0:=by omega
  have lower : 2^n.log2≤n:=(Nat.le_log2 ne).1 (Nat.le_refl _)
  have exp : 2^J=2*2^n.log2:=by
    dsimp [J,texHierarchyClockJMaterial]
    rw [Nat.add_comm, Nat.pow_succ]
    ring
  have bound:=texHierarchyFourthPowerExponentialMaterial J
  rw [exp] at bound
  change J^4≤8192*n
  omega

/-- The actual measured physical candidate search costs O(n)
with an explicit coefficient, once J²,V and initial singleton
candidate templates are physically prepared. This joins the
literal integer predicate and actual selector clock, not a
real-logarithm oracle. -/
theorem texHierarchyPhysicalLambdaSearchLinearMaterial (n : Nat) (positive : 0<n):
    texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
      (texHierarchyClockJMaterial n-1) 1≤458752*n :=by
  have search:=texHierarchyClockLambdaSearchCostMaterial n
  have short:=texHierarchyClockJFourthLeLinearMaterial n positive
  omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

theorem texHierarchyClockBitLengthLeInputMaterial (n : Nat) (positive : 0<n) :
    texHierarchyClockJMaterial n≤n:=by
  have step : ∀ j : Nat,j+1≤2^j:=by
    intro j
    induction j with
    | zero=>decide
    | succ j ih=>
      rw [Nat.pow_succ]
      omega
  have ne : n≠0:=by omega
  have lower : 2^n.log2≤n:=(Nat.le_log2 ne).1 (Nat.le_refl _)
  have bound:=step n.log2
  unfold texHierarchyClockJMaterial
  omega

theorem texHierarchyPhysicalUnaryBitLengthCostMaterial (n : Nat) (positive : 0<n) :
    texHierarchyPhysicalUnaryBitLengthPaidMaterial n≤7*n+6:=by
  have carry:=texHierarchyBinaryCarryTotalBoundMaterial n
  have bits:=texHierarchyClockBitLengthLeInputMaterial n positive
  unfold texHierarchyPhysicalUnaryBitLengthPaidMaterial texHierarchyPhysicalBinaryCountPaidMaterial
  unfold texHierarchyClockJMaterial at bits
  change 2*texHierarchyBinaryCarryTotalMaterial n+3*n+1+1+((1+n.log2)+1+1+((1+n.log2)+2))≤7*n+6
  omega

/-- A fixed linear cost bound for the actual physical n→J,V,J²
ready-frame construction. The J² product fits under the already
proved fourth-power linear bound. No abstract cost supplied. -/
theorem texHierarchyPhysicalClockReadyFromNCostMaterial (n : Nat) (positive : 0<n) :
    texHierarchyPhysicalClockReadyFromNPaidMaterial n≤24750*n:=by
  let J:=texHierarchyClockJMaterial n
  have jp : 0<J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have one : 1≤J:=jp
  have Jle : J≤n:=texHierarchyClockBitLengthLeInputMaterial n positive
  have nbits:=texHierarchyPhysicalUnaryBitLengthCostMaterial n positive
  have jbits:=texHierarchyPhysicalUnaryBitLengthCostMaterial J jp
  have first : 1≤J*J:=by
    simpa only [Nat.one_mul] using Nat.mul_le_mul one one
  have squareLe : J*J≤J^4:=by
    calc
      J*J≤(J*J)*(J*J):=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (J*J) first
      _=J^4:=by ring
  have fourth : J^4≤8192*n:=texHierarchyClockJFourthLeLinearMaterial n positive
  unfold texHierarchyPhysicalClockReadyFromNPaidMaterial
  change texHierarchyPhysicalUnaryBitLengthPaidMaterial n+1+texHierarchyPhysicalUnaryBitLengthPaidMaterial J+
    1+(n+2+1+(J+2))+1+(2+1+((1*(2*J+3)+1)+1+(1*J+2))+1+
      (((J*(2*J+3)+1)+1+(J*J+2))+1+3))≤24750*n
  have distribute : J*(2*J+3)=2*(J*J)+3*J:=by ring
  rw [distribute]
  omega

/-- The measured full nλ clock constructor consumes at most
a fixed constant times the real output length. This is the
linear physical preprocessing budget, including every
actual seam row, not an assumed input clock. -/
theorem texHierarchyPhysicalWholeClockCostMaterial (n : Nat) (positive : 0<n) :
    texHierarchyPhysicalWholeClockPaidMaterial n≤500000*(n*texHierarchyClockLambdaMaterial n):=by
  let lambda:=texHierarchyClockLambdaMaterial n
  have one : 1≤lambda:=(texHierarchyClockLambdaExactMaterial n).1
  have small : n≤n*lambda:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n one
  have ready:=texHierarchyPhysicalClockReadyFromNCostMaterial n positive
  have select:=texHierarchyPhysicalLambdaSearchLinearMaterial n positive
  unfold texHierarchyPhysicalWholeClockPaidMaterial texHierarchyPhysicalClockSelectProductPaidMaterial
  change texHierarchyPhysicalClockReadyFromNPaidMaterial n+1+
    (texHierarchyPhysicalLambdaSearchPaidMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
      (texHierarchyClockJMaterial n-1) 1+1+(n*(2*lambda+3)+1))≤500000*(n*lambda)
  have distribute : n*(2*lambda+3)=2*(n*lambda)+3*n:=by ring
  rw [distribute]
  omega

end TwoTapes.Physical.Preparation
