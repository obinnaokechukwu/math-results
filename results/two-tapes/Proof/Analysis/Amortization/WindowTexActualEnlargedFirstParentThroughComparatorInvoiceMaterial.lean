module
public import WindowTexActualEnlargedFirstIngressMeasuredClockCapMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact enlarged first-parent subtotal through its actual
startup, measured literal C stage/choice/branch, one strict
child, two caller ticks and actual reset, actual cue79 and
first comparator paid cuts. Logical lanes k and physical
blocks independent. The one child price is counted once;
no whole parent tariff or later phase is claimed. -/
theorem texActualEnlargedFirstParentThroughComparatorInvoiceMaterial
    (k blocks K s startup childPaid cuePaid orderPaid : Nat) (positive : 0<s) (Bparent : Int) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let D:=Bparent+Int.ofNat s
    let center:=fun _ : Fin k=>2*L
    let len:=((Bc-2)-Bparent).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bparent).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=len+(stageCut+(List.ofFn bill).sum)
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-D).toNat+1+1
    let branchPaid:=pTime+aTime+(e+(e+e)+2+e)
    let tail:=n+(n+n+(e+e))
    let posPaid:=branchPaid+tail
    let zeroPaid:=(aTime+11)+2
    let ingress:=stagePaid+1+(if e=0 then zeroPaid else posPaid)
    let offset:=if K%2=0 then m-1 else 0
    let resetPaid:=2+K*m+(K*m+(m-offset)+2)
    let startupConstant:=4*blocks+2*K+115
    startup≤startupConstant*L →
    resetPaid≤(2*K+5)*m →
    cuePaid≤(blocks+70)*L →
    orderPaid≤8*L →
    startup+ingress+2+resetPaid+cuePaid+orderPaid≤(startupConstant+(24*k+4*blocks+2*K+155))*L ∧
    (((startup+ingress)+((childPaid+2)+resetPaid))+cuePaid)+orderPaid≤
      childPaid+(startupConstant+(24*k+4*blocks+2*K+155))*L :=by
  intro L e m Bc D center len stageCut n bill stagePaid pTime aTime branchPaid tail posPaid zeroPaid ingress offset resetPaid startupConstant
    startupCap resetCap cueCap orderCap
  have Lpos : 0<L :=Nat.two_pow_pos s
  have strict : e<s :=by
    change texShortExponent s<s
    rw [(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1]
    exact (texActualStrictChildScaleAndDateMaterial s 0 0 0 positive).1
  have mCap : m≤L :=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt strict)
  have sCap : s≤L :=unaryCountSizeBound s
  have eCap : e≤L :=(Nat.le_of_lt strict).trans sCap
  have right : ∀ j,center j+2*m≤4*L :=by
    intro j
    change 2*L+2*m≤4*L
    omega
  have bounds:=texActualEnlargedFirstIngressMeasuredClockCapMaterial k blocks L m s e Bparent Bc D center Lpos mCap sCap eCap right rfl rfl
  have ingressCap : ingress≤(24*k+3*blocks+70)*L :=by
    change stagePaid+1+(if e=0 then zeroPaid else posPaid)≤_
    by_cases zero:e=0
    · rw [ite_eq_left zero]
      exact bounds.2
    · rw [ite_eq_right zero]
      exact bounds.1
  have resetL : resetPaid≤(2*K+5)*L :=resetCap.trans (Nat.mul_le_mul_left _ mCap)
  have two : 2≤2*L :=by
    have h:=Nat.mul_le_mul_left 2 Lpos
    simpa only [Nat.mul_one] using h
  have coeff : startupConstant+(24*k+3*blocks+70)+2+(2*K+5)+(blocks+70)+8=
      startupConstant+(24*k+4*blocks+2*K+155) :=by omega
  have subtotal : startup+ingress+2+resetPaid+cuePaid+orderPaid≤(startupConstant+(24*k+4*blocks+2*K+155))*L :=calc
    _≤startupConstant*L+(24*k+3*blocks+70)*L+2*L+(2*K+5)*L+(blocks+70)*L+8*L :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add startupCap ingressCap) two) resetL) cueCap) orderCap
    _=(startupConstant+(24*k+3*blocks+70)+2+(2*K+5)+(blocks+70)+8)*L :=by simp only [Nat.add_mul]
    _=(startupConstant+(24*k+4*blocks+2*K+155))*L :=congrArg (fun x=>x*L) coeff
  exact ⟨subtotal,calc
    _=childPaid+(startup+ingress+2+resetPaid+cuePaid+orderPaid) :=by ac_rfl
    _≤childPaid+(startupConstant+(24*k+4*blocks+2*K+155))*L :=Nat.add_le_add_left subtotal childPaid⟩

end TwoTapes.Physical.Preparation
