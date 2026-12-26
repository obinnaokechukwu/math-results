module
public import WindowTexActualEnlargedAllLaneFirstTariffMaterial
public import WindowTexActualFirstDecisionMountedResultMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual first startup/cue/lane/final10/corrected-ready/decision clock
fits the manuscript's first parent coefficient. The strict first child
is charged once. Its real measured readiness and first decision are
included, not silently assigned to the next slot. -/
theorem texActualEnlargedFirstMovingDecisionTariffMaterial
    (k blocks K L m prefixPaid childPaid lanePaid finalPaid readyPaid decisionPaid:Nat)
    (kRoom:8≤K) (mL:m≤L) :
    let startupConstant:=4*blocks+2*K+115
    let subtotal:=24*k+4*blocks+2*K+155
    let laneCoeff:=7*K+2*blocks+2*k+114
    let firstTariff:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    prefixPaid≤childPaid+(startupConstant+subtotal)*L →
    lanePaid≤(k*laneCoeff)*L →
    finalPaid≤(K+6)*L →
    readyPaid≤(2*blocks+16)*m →
    decisionPaid≤(2*blocks+3)*m →
    prefixPaid+lanePaid+finalPaid+readyPaid+decisionPaid≤childPaid+(startupConstant+firstTariff)*L :=by
  intro startupConstant subtotal laneCoeff firstTariff initial lanes final ready decision
  have readyL:readyPaid≤(2*blocks+16)*L:=ready.trans (Nat.mul_le_mul_left _ mL)
  have decisionL:decisionPaid≤(2*blocks+3)*L:=decision.trans (Nat.mul_le_mul_left _ mL)
  have bill:prefixPaid+lanePaid+finalPaid+readyPaid+decisionPaid≤
      childPaid+(startupConstant+subtotal+k*laneCoeff+(K+6)+(2*blocks+16)+(2*blocks+3))*L:=by
    calc
      _≤childPaid+(startupConstant+subtotal)*L+(k*laneCoeff)*L+(K+6)*L+(2*blocks+16)*L+(2*blocks+3)*L:=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add initial lanes) final) readyL) decisionL
      _=_:=by simp only [Nat.add_mul,Nat.add_assoc]
  have laneRoom:laneCoeff≤7*K+190+2*(blocks+2)+2*k:=by dsimp only [laneCoeff]; omega
  have baseRoom:subtotal+(K+6)+(2*blocks+16)+(2*blocks+3)≤7*K+8*blocks+166+48*k:=by
    dsimp only [subtotal]
    omega
  have room:startupConstant+subtotal+k*laneCoeff+(K+6)+(2*blocks+16)+(2*blocks+3)≤startupConstant+firstTariff:=by
    calc
      _=startupConstant+((subtotal+(K+6)+(2*blocks+16)+(2*blocks+3))+k*laneCoeff):=by ac_rfl
      _≤startupConstant+((7*K+8*blocks+166+48*k)+k*(7*K+190+2*(blocks+2)+2*k)):=
        Nat.add_le_add_left (Nat.add_le_add baseRoom (Nat.mul_le_mul_left k laneRoom)) startupConstant
      _=_:=rfl
  exact bill.trans (Nat.add_le_add_left (Nat.mul_le_mul_right L room) childPaid)

end TwoTapes.Physical.Preparation
