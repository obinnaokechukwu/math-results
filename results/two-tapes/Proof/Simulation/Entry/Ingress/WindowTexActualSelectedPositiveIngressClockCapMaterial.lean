module
public import WindowUnaryConsumedScheduleClock
public import WindowUnaryLiteralScaleSuccessfulRanks
public import WindowTexShortScaleArithmetic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A fixed explicit scalar cap for the genuine selected positive
startup through the literal paid ingress row. The quantities below
are the actual measured startup cut, the revised arithmetic
classifier (including both extra ticks when e=0), measured allocator
invoice, reverse allocated-slot home scan, genuine parity corner,
and real two-sided Bp author and terminal row. The only numerical
inequalities supplied are those proved by the actual local first
hit and measured allocator. No old elapsed equality is reused.
This is a scalar lemma, not a claim that these physical phases have
been mounted; that actual run is supplied by the separate measured
positive-startup ingress theorem. -/
theorem texActualSelectedPositiveIngressClockCapMaterial (k K s first alloc : Nat)
    (positive : 0<s) :
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let h:=unaryHalvingDepth s
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)
    let arithPaid:=if e=0 then 2+s else u+u
    let firstCut:=cut+arithPaid+alloc+1
    let homeLen:=K*L
    let cornerPaid:=(if K%2=0 then 1 else m)+1
    let cornerAt:=firstCut+(homeLen+cornerPaid)
    let bpPaid:=1+((k+2)*(m+m)+4*(L+L))+(s+1)
    first≤q50+literalScaleClock s h+2*s+1+extraTrimClock (s-h/5) →
    alloc≤(K+11)*L →
    cornerAt+(bpPaid+1)≤(4*k+2*K+115)*L := by
  intro L e u m h q50 localPaid cut arithPaid firstCut homeLen cornerPaid cornerAt bpPaid firstCap allocCap
  have Lpos:0<L := Nat.two_pow_pos _
  have two:2≤L := by
    have a:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt positive)
    simpa only [Nat.pow_one] using a
  have sCap:s≤L := unaryCountSizeBound s
  have eLe:e≤s := by change s-texShortScale s≤s; exact Nat.sub_le _ _
  have uLe:u≤s := by change min s (2+s.log2/5)≤s; exact Nat.min_le_left _ _
  have mLe:m≤L := unaryCountPowMonotone eLe
  have uCap:u≤L := uLe.trans sCap
  have countS:unaryCountCompleteAt s≤12*L := (unaryCountCompleteClock s).2
  have countE:unaryCountCompleteAt e≤12*L := (unaryCountCompleteClock e).2.trans (Nat.mul_le_mul_left 12 mLe)
  have qCap:q50≤19*L := by
    change unaryCountCompleteAt s+L+L+L+L+1+2*s≤19*L
    omega
  have halfClock:2*s*(h+1)≤12*L := unaryHalvingDepthClock s positive
  have scaleCap:literalScaleClock s h≤24*L := by
    have arith : h+h/5≤2*(h+1) := by omega
    have a : literalScaleClock s h≤2*(2*s*(h+1)) := calc
      literalScaleClock s h≤2*s*(h+h/5) := literalScaleClockBudget s h
      _≤2*s*(2*(h+1)) := Nat.mul_le_mul_left (2*s) arith
      _=2*(2*s*(h+1)) := by ac_rfl
    omega
  have trimPos:0<s-h/5 := unaryShortScaleLeavesPositive s positive
  have trimBound:extraTrimClock (s-h/5)≤4*L :=
    (extra_trim_clock_linear _ trimPos).trans (Nat.mul_le_mul_left 4 ((Nat.sub_le _ _).trans sCap))
  have firstBound:first≤50*L := by omega
  have local1:(if e=0 then 0 else s+(s-e+s))≤3*L := by split <;> omega
  have local2:(if e=0 then 0 else unaryCountCompleteAt e)≤12*L := by split <;> omega
  have localBound:localPaid≤20*L := by
    change (if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)≤20*L
    omega
  have twiceBand (n : Nat) : n*(m+m)≤(2*n)*L := calc
    n*(m+m)≤n*(L+L) := Nat.mul_le_mul_left n (by omega)
    _=n*(2*L) := congrArg (fun t:Nat=>n*t) (Nat.two_mul L).symm
    _=(2*n)*L := by ac_rfl
  have bandBound:(k+1)*(m+m)≤(2*k+2)*L := by
    have a:=twiceBand (k+1)
    rw [show 2*(k+1)=2*k+2 by omega] at a
    exact a
  have cutBound:cut≤(2*k+83)*L := by
    change first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)≤(2*k+83)*L
    have bandSplit:(k+1)*(m+m)≤(2*k)*L+2*L := bandBound.trans_eq (Nat.add_mul (2*k) 2 L)
    rw [show (2*k+83)*L=(2*k)*L+83*L from Nat.add_mul (2*k) 83 L]
    omega
  have arithBound:arithPaid≤2*L := by
    dsimp only [arithPaid]
    split <;> omega
  have firstCutBound:firstCut≤(2*k+K+97)*L := calc
    firstCut=cut+arithPaid+alloc+1 := rfl
    _≤(2*k+83)*L+2*L+(K+11)*L+L := by omega
    _=((2*k+83)+2+(K+11)+1)*L := by simp only [Nat.add_mul,Nat.one_mul]
    _=(2*k+K+97)*L := congrArg (fun t:Nat=>t*L) (by omega)
  have cornerBound:cornerPaid≤2*L := by
    dsimp only [cornerPaid]
    split <;> omega
  have cornerAtBound:cornerAt≤(2*k+2*K+99)*L := calc
    cornerAt=firstCut+K*L+cornerPaid := (Nat.add_assoc firstCut (K*L) cornerPaid).symm
    _≤(2*k+K+97)*L+K*L+2*L := by omega
    _=((2*k+K+97)+K+2)*L := by simp only [Nat.add_mul]
    _=(2*k+2*K+99)*L := congrArg (fun t:Nat=>t*L) (by omega)
  have bpBand:(k+2)*(m+m)≤(2*k+4)*L := by
    have a:=twiceBand (k+2)
    rw [show 2*(k+2)=2*k+4 by omega] at a
    exact a
  have bpBound:bpPaid≤(2*k+15)*L := by
    change 1+((k+2)*(m+m)+4*(L+L))+(s+1)≤(2*k+15)*L
    have bpBandSplit:(k+2)*(m+m)≤(2*k)*L+4*L := bpBand.trans_eq (Nat.add_mul (2*k) 4 L)
    rw [show (2*k+15)*L=(2*k)*L+15*L from Nat.add_mul (2*k) 15 L]
    omega
  calc
    cornerAt+(bpPaid+1)≤(2*k+2*K+99)*L+(2*k+15)*L+L := by omega
    _=((2*k+2*K+99)+(2*k+15)+1)*L := by simp only [Nat.add_mul,Nat.one_mul]
    _=(4*k+2*K+115)*L := congrArg (fun t:Nat=>t*L) (by omega)

end TwoTapes.Physical.Preparation
