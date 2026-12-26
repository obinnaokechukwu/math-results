module
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Scalar consequence for one genuine measured logical lane.
The twelve arguments are actual elapsed times, not bank widths.
The separate physical arena size enters the two traversals while
the logical lane count remains k. -/
theorem texActualEnlargedOneLanePaidCapMaterial
    (k blocks K L orderPaid reachPaid reflectPaid broadcastPaid cleanupPaid signPaid highPaid advancePaid incomingPaid clearPaid trailingPaid backPaid : Nat)
    (orderCap : orderPaid≤8*L) (reachCap : reachPaid≤(blocks+7)*L)
    (reflectCap : reflectPaid≤(K+12)*L) (broadcastCap : broadcastPaid≤(2*K+4)*L)
    (cleanupCap : cleanupPaid≤(K+1)*L) (signCap : signPaid≤(blocks+k+13)*L)
    (highCap : highPaid≤(k+11)*L) (advanceCap : advancePaid≤(K+1)*L)
    (incomingCap : incomingPaid≤(K+12)*L) (clearCap : clearPaid≤(K+10)*L)
    (trailingCap : trailingPaid≤26*L) (backCap : backPaid≤9*L) :
    orderPaid+reachPaid+reflectPaid+broadcastPaid+cleanupPaid+signPaid+highPaid+advancePaid+incomingPaid+clearPaid+trailingPaid+backPaid≤
      (7*K+2*blocks+2*k+114)*L :=by
  have coeff : 8+(blocks+7)+(K+12)+(2*K+4)+(K+1)+(blocks+k+13)+(k+11)+
      (K+1)+(K+12)+(K+10)+26+9=7*K+2*blocks+2*k+114 :=by omega
  calc
    _≤8*L+(blocks+7)*L+(K+12)*L+(2*K+4)*L+(K+1)*L+(blocks+k+13)*L+
       (k+11)*L+(K+1)*L+(K+12)*L+(K+10)*L+26*L+9*L :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add orderCap reachCap) reflectCap) broadcastCap) cleanupCap) signCap)
          highCap) advanceCap) incomingCap) clearCap) trailingCap) backCap
    _=(8+(blocks+7)+(K+12)+(2*K+4)+(K+1)+(blocks+k+13)+(k+11)+
      (K+1)+(K+12)+(K+10)+26+9)*L :=by simp only [Nat.add_mul]
    _=(7*K+2*blocks+2*k+114)*L :=congrArg (fun n=>n*L) coeff

/-- Exact final10 clock from native texActualFirstMovingLaunch10Material at
the selected slot width. The positive parent has at least two
cells and its strict child's short ruler is at most half. -/
theorem texActualEnlargedFinalLaneLaunchPaidCapMaterial
    (K L m width : Nat) (large : 2≤L) (half : 2*m≤L) (widthCap : width≤K*m) :
    (4*L+1)+(m+m)+(width+1)≤(K+6)*L :=by
  have mCap : m≤L :=by omega
  have scaled : width≤K*L:=Nat.le_trans widthCap (Nat.mul_le_mul_left K mCap)
  rw [Nat.add_mul]
  omega

private theorem texActualEnlargedFirstLaneListCap (f : List Nat) (C : Nat)
    (h : ∀ n∈f,n≤C) : f.sum≤f.length*C :=by
  induction f with
  | nil=>simp
  | cons a tail ih=>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have rest:=ih (fun i inTail=>h i (by simp [inTail]))
    have first:=h a (by simp)
    omega

/-- The native texActualEnlargedFirstParentThroughComparatorInvoiceMaterial
prior invoice, the
measured per-lane clocks and final10 fit the existing fixed
first-parent tariff. A strict child is charged only once.
Counting the first comparator a second time in this harmless
upper sum is permitted; no equality of measured clocks or
existence of the whole fold is assumed by this arithmetic. -/
theorem texActualEnlargedAllLaneFirstTariffFitsMaterial
    (k blocks K L prefixPaid childPaid finalPaid : Nat) (lanePaid : List Nat) (laneCount : lanePaid.length=k) :
    let startupConstant:=4*blocks+2*K+115
    let subtotal:=24*k+4*blocks+2*K+155
    let laneCoeff:=7*K+2*blocks+2*k+114
    let firstTariff:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    prefixPaid≤childPaid+(startupConstant+subtotal)*L →
    (∀ paid∈lanePaid,paid≤laneCoeff*L) →
    finalPaid≤(K+6)*L →
    prefixPaid+lanePaid.sum+finalPaid≤childPaid+(startupConstant+firstTariff)*L ∧
    prefixPaid+lanePaid.sum+finalPaid≤
      childPaid+texOriginalActualFixedGlobalPrice k K blocks startupConstant*L :=by
  intro startupConstant subtotal laneCoeff firstTariff prior lanes final
  have sumBound : lanePaid.sum≤k*(laneCoeff*L):=calc
    _≤lanePaid.length*(laneCoeff*L):=texActualEnlargedFirstLaneListCap lanePaid (laneCoeff*L) lanes
    _=k*(laneCoeff*L):=congrArg (fun n=>n*(laneCoeff*L)) laneCount
  have joined : prefixPaid+lanePaid.sum+finalPaid≤
      childPaid+(startupConstant+subtotal+k*laneCoeff+(K+6))*L :=calc
    _≤childPaid+(startupConstant+subtotal)*L+k*(laneCoeff*L)+(K+6)*L :=
      Nat.add_le_add (Nat.add_le_add prior sumBound) final
    _=childPaid+(startupConstant+subtotal+k*laneCoeff+(K+6))*L :=by
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  have laneRoom : laneCoeff≤7*K+190+2*(blocks+2)+2*k :=by
    dsimp [laneCoeff]
    omega
  have baseRoom : subtotal+(K+6)≤7*K+8*blocks+166+48*k :=by
    dsimp [subtotal]
    omega
  have room : startupConstant+subtotal+k*laneCoeff+(K+6)≤startupConstant+firstTariff :=calc
    _=startupConstant+((subtotal+(K+6))+k*laneCoeff) :=by ac_rfl
    _≤startupConstant+((7*K+8*blocks+166+48*k)+k*(7*K+190+2*(blocks+2)+2*k)) :=
      Nat.add_le_add_left (Nat.add_le_add baseRoom (Nat.mul_le_mul_left k laneRoom)) startupConstant
    _=startupConstant+firstTariff :=rfl
  have firstBound:=Nat.le_trans joined (Nat.add_le_add_left (Nat.mul_le_mul_right L room) childPaid)
  have globalRoom : startupConstant+firstTariff≤texOriginalActualFixedGlobalPrice k K blocks startupConstant :=by
    have h:=(texOriginalActualFixedGlobalPriceCoversBills k K blocks startupConstant).2.2
    dsimp [firstTariff]
    omega
  exact ⟨firstBound,Nat.le_trans firstBound (Nat.add_le_add_left (Nat.mul_le_mul_right L globalRoom) childPaid)⟩

end TwoTapes.Physical.Preparation
