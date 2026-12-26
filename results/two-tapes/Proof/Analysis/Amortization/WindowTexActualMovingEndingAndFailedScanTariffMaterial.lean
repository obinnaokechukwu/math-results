module
public import WindowTexActualMovingPostHomesAfterDecisionMaterial
public import WindowTexActualR6FailedScanAndFirstBranchMeasuredMaterialFromLowChart
public import WindowTexActualMovingWritebackPaidTariffMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact countdown, wall, all-lane writeback, decision and actual
selected failed-reanchor or true-last-home bill after the real
retire/last flag author. It is charged outside the ordinary moving
slot's child-width tariff. The counter j and all coordinates refer
to the same measured post state. -/
theorem texActualMovingEndingPaidCapMaterial
    (k blocks K s L m u j bPaid dPaid:Nat) (W Bc ALo baseB:Int)
    (mp:0<m) (mL:m≤L) (up:0<u) (uCap:u≤2*m) (sL:s≤L)
    (width:2^u*m=L) (live:j<2^u)
    (layout:Bc=W+Int.ofNat ((blocks+2)*m))
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (baseLow:W≤baseB) (baseHigh:baseB≤Bc-1)
    (near:W≤ALo)
    (laneCap:bPaid≤k*((102+3*K+2*k)*L))
    (decisionCap:dPaid≤(2*blocks+3)*m) :
    let last:=j+1=2^u
    let flagPaid:=if last then 1 else m+4
    let d:=((Bc-1)-baseB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let rPaid:=d+u+u+(j*(2*u+1+K*m)+2*u)
    let wPaid:=(ALo-W).toNat+1+1+1+1+(6*m+1)
    let failedHome:=((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let lastHome:=s+4*L+1+6*m+1
    flagPaid+rPaid+wPaid+bPaid+dPaid+(if last then lastHome else failedHome)≤
      (5*blocks+4*K+86+k*(102+3*K+2*k))*L := by
  intro last flagPaid d rPaid wPaid failedHome lastHome
  have highDist : (Bc-1)-1-ALo=Int.ofNat (u-1):=by omega
  have highNat : ((Bc-1)-1-ALo).toNat=u-1:=(congrArg Int.toNat highDist).trans (Int.toNat_natCast _)
  have uNonneg:0≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
  have aBound:ALo≤Bc-1:=by omega
  have baseDist:((Bc-1)-baseB).toNat≤(blocks+2)*m:=by
    have nn:0≤(Bc-1)-baseB:=by omega
    have cap:(Bc-1)-baseB≤Int.ofNat ((blocks+2)*m):=by omega
    exact Int.ofNat_le.mp (calc
      Int.ofNat (((Bc-1)-baseB).toNat)=(Bc-1)-baseB:=Int.toNat_of_nonneg nn
      _≤_:=cap)
  have wallDist:(ALo-W).toNat≤(blocks+2)*m:=by
    have nn:0≤ALo-W:=by omega
    have cap:ALo-W≤Int.ofNat ((blocks+2)*m):=by omega
    exact Int.ofNat_le.mp (calc
      Int.ofNat ((ALo-W).toNat)=ALo-W:=Int.toNat_of_nonneg nn
      _≤_:=cap)
  have failedDist:((Bc-1)-(W+Int.ofNat (6*m))).toNat≤(blocks+2)*m:=by
    by_cases nn:0≤(Bc-1)-(W+Int.ofNat (6*m))
    · have sixNonneg:0≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
      have cap:(Bc-1)-(W+Int.ofNat (6*m))≤Int.ofNat ((blocks+2)*m):=by omega
      exact Int.ofNat_le.mp (calc
        Int.ofNat (((Bc-1)-(W+Int.ofNat (6*m))).toNat)=(Bc-1)-(W+Int.ofNat (6*m)):=Int.toNat_of_nonneg nn
        _≤_:=cap)
    · have z:((Bc-1)-(W+Int.ofNat (6*m))).toNat=0:=Int.toNat_of_nonpos (by omega)
      rw [z]
      exact Nat.zero_le _
  have inner:2*u+1+K*m≤(K+5)*m:=by rw [Nat.add_mul]; omega
  have jm:j*m≤L:=by rw [←width]; exact Nat.mul_le_mul_right m live.le
  have walk:j*(2*u+1+K*m)≤(K+5)*L:=calc
    _≤j*((K+5)*m):=Nat.mul_le_mul_left j inner
    _=(K+5)*(j*m):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left _ jm
  have resetCap:rPaid≤(blocks+15)*m+(K+5)*L:=by
    dsimp only [rPaid,d]
    rw [highNat]
    simp only [Nat.add_mul] at *
    omega
  have wallCap:wPaid≤(blocks+13)*m:=by
    dsimp [wPaid]
    rw [Nat.add_mul]
    have b:(blocks+2)*m=blocks*m+2*m:=Nat.add_mul _ _ _
    omega
  have homeCap:(if last then lastHome else failedHome)≤(blocks+8)*m+5*L:=by
    by_cases h:last
    · rw [ite_eq_left h]
      dsimp [lastHome]
      simp only [Nat.add_mul]
      omega
    · rw [ite_eq_right h]
      dsimp [failedHome]
      rw [highNat]
      simp only [Nat.add_mul]
      have b:(blocks+2)*m=blocks*m+2*m:=Nat.add_mul _ _ _
      omega
  have flagCap:flagPaid≤5*m:=by
    dsimp [flagPaid]
    split <;> omega
  have joined:flagPaid+rPaid+wPaid+bPaid+dPaid+(if last then lastHome else failedHome)≤
      (5*blocks+44)*m+(K+10)*L+k*((102+3*K+2*k)*L):=calc
    _≤5*m+((blocks+15)*m+(K+5)*L)+(blocks+13)*m+k*((102+3*K+2*k)*L)+(2*blocks+3)*m+((blocks+8)*m+5*L):=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add flagCap resetCap) wallCap) laneCap) decisionCap) homeCap
    _=_:=by ring
  calc
    _≤_:=joined
    _≤(5*blocks+44)*L+(K+10)*L+k*((102+3*K+2*k)*L):=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ mL) (Nat.le_refl _)) (Nat.le_refl _)
    _=(5*blocks+K+54+k*(102+3*K+2*k))*L:=by ring
    _≤(5*blocks+4*K+86+k*(102+3*K+2*k))*L:=Nat.mul_le_mul_right L (by omega)

/-- The genuine failure-clear/countdown scan and its reached branch
clock are paid separately after the post writeback, only on the
observed failed route. Bound both actual branch continuations by
the existing late tariff, not the success moving tariff. -/
theorem texActualMovingFailedScanBranchPaidCapMaterial
    (k blocks K s L m u stopped:Nat) (A1 Bp W Bc ALo:Int)
    (_mp:0<m) (mL:m≤L) (up:0<u) (uCap:u≤2*m) (sL:s≤L)
    (width:2^u*m=L) (live:stopped<2^u)
    (layout:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1)
    (right:Bc=W+Int.ofNat ((blocks+2)*m))
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (homeLow:Bp≤ALo) :
    let firstPaid:=(u+u)+(stopped*(1+(4*u+3+K*m))+1)
    let clock:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    let middleA:=A1+Int.ofNat (stopped*(K*m))
    let homeTime:=(middleA-A1).toNat+1+((ALo-Bp).toNat+1)
    firstPaid+clock+(if stopped+1=2^u then homeTime else 1+K*m)≤
      (5*K+150+6*(blocks+2)+56*k)*L := by
  intro firstPaid clock middleA homeTime
  have uSucc:Int.ofNat (u-1)+1=Int.ofNat u:=(congrArg Int.ofNat (Nat.sub_add_cancel (show 1≤u from up)))
  have uNonneg:0≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
  have dist1:(Bc-1)-ALo=Int.ofNat u:=by omega
  have dist2:(Bc-1)-1-ALo=Int.ofNat (u-1):=by omega
  have clockCap:clock≤10*m:=by
    dsimp [clock]
    have firstNat:((Bc-1)-ALo).toNat=u:=(congrArg Int.toNat dist1).trans (Int.toNat_natCast _)
    have secondNat:((Bc-1)-1-ALo).toNat=u-1:=(congrArg Int.toNat dist2).trans (Int.toNat_natCast _)
    rw [firstNat,secondNat]
    omega
  have stoppedM:stopped*m≤L:=by rw [←width]; exact Nat.mul_le_mul_right m live.le
  have step:1+(4*u+3+K*m)≤(K+12)*m:=by rw [Nat.add_mul]; omega
  have scan:stopped*(1+(4*u+3+K*m))≤(K+12)*L:=calc
    _≤stopped*((K+12)*m):=Nat.mul_le_mul_left stopped step
    _=(K+12)*(stopped*m):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left _ stoppedM
  have scanCap:firstPaid≤(K+12)*L+5*m:=by dsimp [firstPaid]; omega
  have aDist:(middleA-A1).toNat=stopped*(K*m):=by
    have x:middleA-A1=Int.ofNat (stopped*(K*m)):=by dsimp [middleA]; omega
    exact (congrArg Int.toNat x).trans (Int.toNat_natCast _)
  have aCap:stopped*(K*m)≤K*L:=calc
    _=K*(stopped*m):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left _ stoppedM
  have bDist:(ALo-Bp).toNat≤s+4*L+1+(blocks+2)*m:=by
    have nn:0≤ALo-Bp:=by omega
    have cap:ALo-Bp≤Int.ofNat (s+4*L+1+(blocks+2)*m):=by
      have splitCast:Int.ofNat (s+4*L+1+(blocks+2)*m)=Int.ofNat s+Int.ofNat (4*L)+1+Int.ofNat ((blocks+2)*m):=rfl
      have aLe:ALo≤Bc:=by omega
      have whole:Bc-Bp=Int.ofNat (s+4*L+1+(blocks+2)*m):=by
        rw [splitCast,right,layout]
        omega
      calc
        ALo-Bp ≤ Bc-Bp := by omega
        _ = _ := whole
    exact Int.ofNat_le.mp (calc
      Int.ofNat ((ALo-Bp).toNat)=ALo-Bp:=Int.toNat_of_nonneg nn
      _≤_:=cap)
  have branchCap:(if stopped+1=2^u then homeTime else 1+K*m)≤(K+5)*L+(blocks+5)*m:=by
    by_cases last:stopped+1=2^u
    · rw [ite_eq_left last]
      dsimp [homeTime]
      rw [aDist]
      simp only [Nat.add_mul] at bDist ⊢
      omega
    · rw [ite_eq_right last]
      have km:K*m≤K*L:=Nat.mul_le_mul_left _ mL
      simp only [Nat.add_mul]
      omega
  calc
    _≤((K+12)*L+5*m)+10*m+((K+5)*L+(blocks+5)*m):=
      Nat.add_le_add (Nat.add_le_add scanCap clockCap) branchCap
    _=(2*K+17)*L+(blocks+20)*m:=by ring
    _≤(2*K+17)*L+(blocks+20)*L:=Nat.add_le_add_left (Nat.mul_le_mul_left _ mL) _
    _=(2*K+blocks+37)*L:=by ring
    _≤(5*K+150+6*(blocks+2)+56*k)*L:=Nat.mul_le_mul_right _ (by omega)

end TwoTapes.Physical.Preparation
