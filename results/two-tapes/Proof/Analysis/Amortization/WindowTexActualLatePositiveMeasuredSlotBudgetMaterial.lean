module
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedLateCodeThreeExactPaidCapMaterial
public import WindowTexActualLatePositivePostScalarCapMaterial
public import WindowTexActualLatePositiveMeasuredGeometryTariffMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Only the literal scalar positive pre costs, with the actual
measured lane-list cap as an explicit bound. No heavy physical tables
are imported into this arithmetic leaf. -/
theorem texActualLatePositivePreScalarCapMaterial (k blocks m L s e u dist aDist lanePaid:Nat)
    (large:2≤L) (mL:m≤L) (uL:u≤L) (sL:s≤L) (eL:e≤L)
    (distBound:dist≤s+4*L+(blocks+2)*m)
    (aDistBound:aDist≤4*L+(blocks+2)*m)
    (laneCap:lanePaid≤22*(k*L)) :
    let n:=4*m+1
    let shortPaid:=u+(m+(m+m))+u
    let cut:=(u+(4*m+2))+((4*m+1)+(dist+1+s))
    let preBranch:=((s+1)+(e+(e+e))+s)+(aDist+1+1)+(e+(e+e)+e)+(n+(n+n+(e+e)))
    let prePaid:=shortPaid+(cut+lanePaid+1+preBranch)
    prePaid≤54*L+2*((blocks+2)*L)+22*(k*L) := by
  intro n shortPaid cut preBranch prePaid
  have mB:(blocks+2)*m≤(blocks+2)*L:=Nat.mul_le_mul_left (blocks+2) mL
  have distCap:dist≤5*L+(blocks+2)*L:=by omega
  have aDistCap:aDist≤4*L+(blocks+2)*L:=by omega
  have shortCap:shortPaid≤5*L:=by dsimp [shortPaid]; omega
  have cutCap:cut≤17*L+(blocks+2)*L:=by dsimp [cut]; omega
  have branchPreCap:preBranch≤31*L+(blocks+2)*L:=by dsimp [preBranch,n]; omega
  change shortPaid+ (cut+lanePaid+1+preBranch)≤_
  omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Scalar bill of the actual late positive slot: range4 short,
actual stage and positive child ingress, two caller ticks, actual
range3 repaint, code3 return/writeback and D-start branch19.
Distances are the literal measured parent-corridor lengths, and
the terminal branch additionally counts the actual reached A and
B home walks. This fits the original late direct failure tariff
without enlarging the fixed global price. -/
theorem texActualSelectedLatePositiveExactSlotTariffMaterial
    (k blocks K m L s e u dist aDist homeA homeB:Nat) (terminal:Bool)
    (center:Fin k→Nat)
    (mp:0<m) (large:2≤L) (mL:m≤L) (uL:u≤L) (sL:s≤L) (eL:e≤L)
    (right:∀ j,center j+2*m≤4*L)
    (distBound:dist≤s+4*L+(blocks+2)*m)
    (aDistBound:aDist≤4*L+(blocks+2)*m)
    (homeABound:homeA≤K*L)
    (homeBBound:homeB≤s+4*L+(blocks+2)*m) :
    let n:=4*m+1
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lanePaid:=(List.ofFn bill).sum
    let shortPaid:=u+(m+(m+m))+u
    let cut:=(u+(4*m+2))+((4*m+1)+(dist+1+s))
    let preBranch:=((s+1)+(e+(e+e))+s)+(aDist+1+1)+(e+(e+e)+e)+(n+(n+n+(e+e)))
    let prePaid:=shortPaid+(cut+lanePaid+1+preBranch)
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+(dist+1+s))
    let codePaid:=prepPaid+1+(readPaid+lanePaid)
    let branchPaid:=aDist+2+3*u+(if terminal then homeA+1+(homeB+1) else 1+K*m)
    prePaid+2+(paintPaid+codePaid+branchPaid)≤(5*K+150+6*(blocks+2)+56*k)*L := by
  intro n bill lanePaid shortPaid cut preBranch prePaid paintPaid prepPaid readPaid codePaid branchPaid
  have writer:=texActualSelectedLateCodeThreeWriterPaidCapMaterial k m L s center right
  have writerCap:lanePaid≤22*(k*L):=calc
    _≤k*(8*L+10*m+2*s+4):=writer
    _≤k*(22*L):=Nat.mul_le_mul_left k (by omega)
    _=22*(k*L):=by ac_rfl
  have preCap:prePaid≤54*L+2*((blocks+2)*L)+22*(k*L):=
    texActualLatePositivePreScalarCapMaterial k blocks m L s e u dist aDist lanePaid large mL uL sL eL distBound aDistBound writerCap
  have postCap:paintPaid+codePaid+branchPaid≤5*(K*L)+53*L+3*((blocks+2)*L)+22*(k*L):=
    texActualLatePositivePostScalarCapMaterial k blocks K m L s e u dist aDist homeA homeB lanePaid terminal
      mp large mL uL sL eL distBound aDistBound homeABound homeBBound writerCap
  have whole:prePaid+2+(paintPaid+codePaid+branchPaid)≤
      5*(K*L)+108*L+5*((blocks+2)*L)+44*(k*L):=by omega
  have room:5*(K*L)+108*L+5*((blocks+2)*L)+44*(k*L)≤
      (5*K+150+6*(blocks+2)+56*k)*L:=by
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  exact Nat.le_trans whole room

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Apply the original late-direct tariff to the exact measured
positive slot clocks. The first physical stage is at D=Bp+s after
its real measured seek, so both positive ingress and branch19 use
the same actual D-to-right distance. The terminal writer head is
the one from actual code3, inside the parent frame. -/
theorem texActualLatePositiveMeasuredSlotBudgetMaterial
    (k blocks K L m s e u prePaid postPaid:Nat) (terminal:Bool)
    (A1 Bp Bc ALo writerHead:Int) (center:Fin k→Nat)
    (parentScale:L=2^s) (childScale:m=2^e) (strict:e<s)
    (uFit:u≤2*m) (up:0<u)
    (layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (span:Bp+Int.ofNat s≤Bc-1) (parentSpan:Bp≤Bc-2)
    (high:ALo+Int.ofNat (u-1)=Bc-2) (arithRange:Bp≤ALo)
    (writerRange:A1≤writerHead ∧ writerHead≤A1+Int.ofNat (K*L))
    (right:∀ j,center j+2*m≤4*L) :
    let dist:=(Bc-2-Bp).toNat
    let aDist:=((Bc-1)-(Bp+Int.ofNat s)).toNat
    let homeA:=(writerHead-A1).toNat
    let homeB:=(ALo-Bp).toNat
    let n:=4*m+1
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lanePaid:=(List.ofFn bill).sum
    let shortPaid:=u+(m+(m+m))+u
    let cut:=(u+(4*m+2))+((4*m+1)+(dist+1+s))
    let preBranch:=((s+1)+(e+(e+e))+s)+(aDist+1+1)+(e+(e+e)+e)+(n+(n+n+(e+e)))
    prePaid=shortPaid+(cut+lanePaid+1+preBranch) →
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+(dist+1+s))
    let codePaid:=prepPaid+1+(readPaid+lanePaid)
    let branchClock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    postPaid=paintPaid+codePaid+(branchClock+(if terminal then homeA+1+(homeB+1) else 1+K*m)) →
    prePaid+2+postPaid≤(5*K+150+6*(blocks+2)+56*k)*L := by
  intro dist aDist homeA homeB n bill lanePaid shortPaid cut preBranch preExact paintPaid prepPaid readPaid codePaid branchClock postExact
  obtain ⟨mp,large,mL,uL,sL,eL,dBound,aBound,ha,hb⟩:=
    texActualLatePositiveMeasuredGeometryTariffMaterial blocks K L m s e u A1 Bp Bc ALo writerHead
      parentScale childScale strict uFit up layout span parentSpan high arithRange writerRange
  have branchExact:branchClock=aDist+2+3*u:=
    texActualSelectedLateCodeThreeDStartBranchPaidMaterial (Bp+Int.ofNat s) Bc ALo u up span high
  rw [branchExact] at postExact
  rw [preExact,postExact]
  exact texActualSelectedLatePositiveExactSlotTariffMaterial k blocks K m L s e u dist aDist homeA homeB terminal center
    mp large mL uL sL eL right dBound aBound ha hb

end TwoTapes.Physical.Preparation
