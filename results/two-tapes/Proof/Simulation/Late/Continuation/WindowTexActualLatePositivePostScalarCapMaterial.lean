module
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal scalar post clock of the actual positive returned child:
repaint, code3 and D-start branch, with terminal physical homes or a
nonlast advance. The lane clock is the already measured list bound. -/
theorem texActualLatePositivePostScalarCapMaterial (k blocks K m L s e u dist aDist homeA homeB lanePaid:Nat)
    (terminal:Bool) (mp:0<m) (large:2≤L) (mL:m≤L) (uL:u≤L) (sL:s≤L) (eL:e≤L)
    (distBound:dist≤s+4*L+(blocks+2)*m)
    (aDistBound:aDist≤4*L+(blocks+2)*m)
    (homeABound:homeA≤K*L) (homeBBound:homeB≤s+4*L+(blocks+2)*m)
    (laneCap:lanePaid≤22*(k*L)) :
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+(dist+1+s))
    let codePaid:=prepPaid+1+(readPaid+lanePaid)
    let branchPaid:=aDist+2+3*u+(if terminal then homeA+1+(homeB+1) else 1+K*m)
    paintPaid+codePaid+branchPaid≤5*(K*L)+53*L+3*((blocks+2)*L)+22*(k*L) := by
  intro paintPaid prepPaid readPaid codePaid branchPaid
  have mK:K*m≤K*L:=Nat.mul_le_mul_left K mL
  have mB:(blocks+2)*m≤(blocks+2)*L:=Nat.mul_le_mul_left (blocks+2) mL
  have distCap:dist≤5*L+(blocks+2)*L:=by omega
  have aDistCap:aDist≤4*L+(blocks+2)*L:=by omega
  have homeBCap:homeB≤5*L+(blocks+2)*L:=by omega
  have choiceCap:(if K%2=0 then 1 else m)≤m:=by split <;> omega
  have paintCap:paintPaid≤2*(K*L)+8*L:=by dsimp [paintPaid]; omega
  have codeCap:codePaid≤2*(K*L)+31*L+(blocks+2)*L+22*(k*L):=by
    change ((K*m+K*m+2)+(4*m+2))+1+
      (((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+(dist+1+s))+lanePaid)≤_
    omega
  have tailCap:(if terminal then homeA+1+(homeB+1) else 1+K*m)≤K*L+6*L+(blocks+2)*L:=by
    split <;> omega
  have branchCap:branchPaid≤K*L+14*L+2*((blocks+2)*L):=by dsimp [branchPaid]; omega
  omega

end TwoTapes.Physical.Preparation
