module
public import WindowTexActualLatePositiveMeasuredSlotBudgetMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual zero-child route pays the separate zero ten-bank
rather than the positive shelf/header branch. Its measured branch
clock is aDist+13 (one real switch is separate). Bound it by the
same fixed original late tariff using upper domination only: no
claim that the zero and positive physical clocks are equal. -/
theorem texActualLateZeroMeasuredSlotBudgetMaterial
    (k blocks K L m s u prePaid postPaid:Nat) (terminal:Bool)
    (A1 Bp Bc ALo writerHead:Int) (center:Fin k → Nat)
    (parentScale:L=2^s) (childScale:m=1) (positive:0<s)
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
    prePaid=shortPaid+(cut+lanePaid+1+(aDist+1+1+11)) →
    let paintPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let prepPaid:=(K*m+K*m+2)+(4*m+2)
    let readPaid:=(((4*m+1)+2)+(4*m+1))+(((4*m+1)+1)+1+(dist+1+s))
    let codePaid:=prepPaid+1+(readPaid+lanePaid)
    let branchClock:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u
    postPaid=paintPaid+codePaid+(branchClock+(if terminal then homeA+1+(homeB+1) else 1+K*m)) →
    prePaid+2+postPaid≤(5*K+150+6*(blocks+2)+56*k)*L :=by
  intro dist aDist homeA homeB n bill lanePaid shortPaid cut preExact paintPaid prepPaid readPaid codePaid branchClock postExact
  let chargedPre:=shortPaid+(cut+lanePaid+1+(((s+1)+(0+(0+0))+s)+(aDist+1+1)+(0+(0+0)+0)+(n+(n+n+(0+0)))))
  have dom:prePaid≤chargedPre:=by rw [preExact]; dsimp [chargedPre,n]; omega
  have bound:=texActualLatePositiveMeasuredSlotBudgetMaterial k blocks K L m s 0 u chargedPre postPaid terminal
    A1 Bp Bc ALo writerHead center parentScale (by rw [childScale]) positive uFit up layout span parentSpan high arithRange writerRange right
  have charged:chargedPre+2+postPaid≤(5*K+150+6*(blocks+2)+56*k)*L:=by
    apply bound
    · rfl
    · change postPaid=paintPaid+(prepPaid+1+(((((4*m+1)+2)+0)+(4*m+1))+(((4*m+1)+(0+1))+1+(dist+1+s))+lanePaid))+
        (branchClock+(if terminal then homeA+1+(homeB+1) else 1+K*m))
      simpa only [Nat.add_zero,Nat.zero_add] using postExact
  omega

end TwoTapes.Physical.Preparation
