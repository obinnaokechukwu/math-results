module
public import WindowTexActualEnlargedFirstParentThroughComparatorInvoiceMaterial
public import WindowTexActualEnlargedFirstMovingDecisionTariffMaterial
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Parent-only bill of the actual first causal datum. The first
datum prePaid is the measured startup plus the literal first
ingress, and its postPaid is the same measured reset, cue79,
whole lane prefix including final10, corrected-ready and decision.
The strict first child clock is excluded, while the two real caller
ticks are charged once. The measured whole-lane receipt already
bounds lane prefix plus final10 together; do not count them again. -/
theorem texActualFirstCausalDatumMeasuredTariffMaterial {Report Reply:Type}
    (k blocks K s startup cuePaid laneAndFinal readyPaid decisionPaid startupConstant:Nat)
    (positive:0<s) (Kroom:8≤K) (Bp:Int)
    (d:TexActualCausalFrameSlotDatumMaterial Report Reply) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let D:=Bp+Int.ofNat s
    let center:=fun _ : Fin k=>2*L
    let len:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=len+(stageCut+(List.ofFn bill).sum)
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-D).toNat+1+1
    let ingress:=stagePaid+1+(if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e))))
    let resetPaid:=2+K*m+(K*m+(m-(if K%2=0 then m-1 else 0))+2)
    let measuredStartup:=4*blocks+2*K+115
    let _subtotal:=24*k+4*blocks+2*K+155
    let laneCoeff:=7*K+2*blocks+2*k+114
    let firstTariff:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    measuredStartup≤startupConstant →
    startup≤measuredStartup*L →
    resetPaid≤(2*K+5)*m →
    cuePaid≤(blocks+70)*L →
    laneAndFinal≤(k*laneCoeff+K+6)*L →
    readyPaid≤(2*blocks+16)*m →
    decisionPaid≤(2*blocks+3)*m →
    d.prePaid=startup+ingress →
    d.postPaid=resetPaid+cuePaid+laneAndFinal+(readyPaid+decisionPaid) →
    d.prePaid+2+d.postPaid≤(startupConstant+firstTariff)*L := by
  intro L e m Bc D center len stageCut n bill stagePaid pTime aTime ingress resetPaid measuredStartup subtotal laneCoeff firstTariff
    startupRoom startupCap resetCap cueCap laneCap readyCap decisionCap preExact postExact
  have strict : e<s :=by
    change texShortExponent s<s
    rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]
    exact (texActualStrictChildScaleAndDateMaterial s 0 0 0 positive).1
  have mL:m≤L:=Nat.pow_le_pow_right (by decide : 0<2) strict.le
  have prior:=texActualEnlargedFirstParentThroughComparatorInvoiceMaterial k blocks K s startup 0 cuePaid 0 positive Bp
    startupCap resetCap cueCap (Nat.zero_le _)
  have priorCap:startup+ingress+2+resetPaid+cuePaid≤(measuredStartup+subtotal)*L:=by
    have typed:startup+ingress+2+resetPaid+cuePaid+0≤(measuredStartup+subtotal)*L:=prior.1
    simpa only [Nat.add_zero] using typed
  have readyL:readyPaid≤(2*blocks+16)*L:=readyCap.trans (Nat.mul_le_mul_left _ mL)
  have decisionL:decisionPaid≤(2*blocks+3)*L:=decisionCap.trans (Nat.mul_le_mul_left _ mL)
  have joined:startup+ingress+2+resetPaid+cuePaid+laneAndFinal+readyPaid+decisionPaid≤
      (measuredStartup+subtotal+k*laneCoeff+(K+6)+(2*blocks+16)+(2*blocks+3))*L :=by
    calc
      _≤(measuredStartup+subtotal)*L+(k*laneCoeff+K+6)*L+(2*blocks+16)*L+(2*blocks+3)*L :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add priorCap laneCap) readyL) decisionL
      _=_:=by simp only [Nat.add_mul]; omega
  have laneRoom:laneCoeff≤7*K+190+2*(blocks+2)+2*k:=by dsimp [laneCoeff]; omega
  have baseRoom:subtotal+(K+6)+(2*blocks+16)+(2*blocks+3)≤7*K+8*blocks+166+48*k:=by
    dsimp [subtotal]
    omega
  have coeff:measuredStartup+subtotal+k*laneCoeff+(K+6)+(2*blocks+16)+(2*blocks+3)≤startupConstant+firstTariff:=by
    calc
      _=measuredStartup+((subtotal+(K+6)+(2*blocks+16)+(2*blocks+3))+k*laneCoeff):=by ac_rfl
      _≤startupConstant+((7*K+8*blocks+166+48*k)+k*(7*K+190+2*(blocks+2)+2*k)):=
        Nat.add_le_add startupRoom (Nat.add_le_add baseRoom (Nat.mul_le_mul_left k laneRoom))
      _=_:=rfl
  rw [preExact,postExact]
  calc
    _=startup+ingress+2+resetPaid+cuePaid+laneAndFinal+readyPaid+decisionPaid:=by ac_rfl
    _≤_:=joined.trans (Nat.mul_le_mul_right L coeff)

end TwoTapes.Physical.Preparation
