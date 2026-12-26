module
public import WindowUnarySignedRulerDrive
public import WindowUnaryRulerAlternation
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact two read-only phases after the actual painted
short prefix: continue A to the genuine whole-slot high
while B parks at the attained short low, then rewind B to
its original high while A parks. Both are measured on the
successive reached views of the very same painted run.
The final A crossing row is deliberately not included. -/
theorem texActualBroadcastAfterPaintTailBackMaterial {a b : Nat}
    (paint : Table 2 a b) (slotHigh : Fin a→Bool) (highB : Fin b→Bool)
    (c : Configuration 2 a b) (m width : Nat) (mp : 0<m) (fit : m≤width)
    (ownsA ownsB : Int→Prop) :
    let mid:=run paint c m
    mid.headA=c.headA+Int.ofNat (m-1) →
    mid.headB=signedRulerAddress c.headB .left (m-1) →
    mid.tapeB=c.tapeB →
    (∀ z,slotHigh (mid.tapeA z)=slotHigh (c.tapeA z)) →
    (∀ i<width,slotHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width)) →
    (∀ i<m,highB (c.tapeB (signedRulerAddress c.headB .left i))=decide (i=0)) →
    (∀ i≤width,ownsA (c.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (signedRulerAddress c.headB .left i)) →
    let tailSeed:=phaseSpliceView (0:Fin 2) mid
    let tail:=signedRulerDriveTable (b:=b) slotHigh .right .stay false
    let u:=width-m+1
    let tailOut:=run tail tailSeed u
    let backSeed:=phaseSpliceView (0:Fin 2) tailOut
    let back:=rulerSwapTable (signedRulerDriveTable (b:=a) highB .right .stay false)
    ReadOnlyBankRun tail tailSeed u 1 (c.headA+Int.ofNat (width-1))
      (signedRulerAddress c.headB .left (m-1)) ownsA ownsB ∧
    ReadOnlyBankRun back backSeed m 1 (c.headA+Int.ofNat (width-1)) c.headB ownsA ownsB := by
  intro mid paintedA paintedB paintedTape kept whole mirror leaseA leaseB tailSeed tail u tailOut backSeed back
  have up : 0<u := by change 0<width-m+1; omega
  have midA : tailSeed.headA=c.headA+Int.ofNat (m-1) := paintedA
  have midB : tailSeed.headB=signedRulerAddress c.headB .left (m-1) := paintedB
  have addr (i : Nat) : signedRulerAddress tailSeed.headA .right i=c.headA+Int.ofNat (m-1+i) := by
    rw [midA]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have tailChart (i : Nat) (hi : i<u) : slotHigh (tailSeed.tapeA (signedRulerAddress tailSeed.headA .right i))=decide (i+1=u) := by
    rw [addr]
    change slotHigh (mid.tapeA (c.headA+Int.ofNat (m-1+i)))=_
    rw [kept]
    have pos : m-1+i<width := by change i<width-m+1 at hi; omega
    exact (whole _ pos).trans (decide_eq_decide.mpr (by change m-1+i+1=width ↔ i+1=width-m+1; omega))
  have tailLeaseA (i : Nat) (hi : i<u) : ownsA (signedRulerAddress tailSeed.headA .right i) := by
    rw [addr]
    exact leaseA _ (by change i<width-m+1 at hi; omega)
  have tailLeaseB (i : Nat) (_ : i≤(if false then u else u-1)) : ownsB (signedRulerAddress tailSeed.headB .stay i) := by
    rw [midB]
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using leaseB (m-1) (by omega)
  obtain ⟨tailEarly,tailEnd,tailVisits⟩:=signedRulerDriveRun slotHigh .right .stay false tailSeed u up rfl
    tailChart ownsA ownsB tailLeaseA tailLeaseB
  have tailPose : tailOut=⟨1,mid.tapeA,c.tapeB,c.headA+Int.ofNat (width-1),signedRulerAddress c.headB .left (m-1)⟩ := by
    have endEq : tailOut=⟨1,tailSeed.tapeA,tailSeed.tapeB,signedRulerAddress tailSeed.headA .right (u-1),
      signedRulerAddress tailSeed.headB .stay (u-1)⟩ := tailEnd
    rw [addr (u-1),midB] at endEq
    have nEq : m-1+(u-1)=width-1 := by change m-1+(width-m+1-1)=width-1; omega
    rw [nEq] at endEq
    have bTape : tailSeed.tapeB=c.tapeB := paintedTape
    have aTape : tailSeed.tapeA=mid.tapeA := rfl
    rw [bTape,aTape] at endEq
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using endEq
  have first : ReadOnlyBankRun tail tailSeed u 1 (c.headA+Int.ofNat (width-1))
      (signedRulerAddress c.headB .left (m-1)) ownsA ownsB := by
    refine ⟨?_,?_,tailVisits⟩
    · intro t ht bad
      have state : (run tail tailSeed t).state=0 := congrArg Configuration.state (tailEarly t ht)
      rw [state] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · have bTape : tailSeed.tapeB=c.tapeB := paintedTape
      rw [bTape]
      exact tailPose
  let swapped:=rulerSwapCfg backSeed
  let backRaw:=signedRulerDriveTable (b:=a) highB .right .stay false
  have backAddr (i : Nat) (hi : i<m) : signedRulerAddress swapped.headA .right i=signedRulerAddress c.headB .left (m-1-i) := by
    have lim : i≤m-1 := by omega
    change signedRulerAddress tailOut.headB .right i=_
    rw [tailPose]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.neg_mul,Int.ofNat_eq_natCast,Int.natCast_sub lim]
    omega
  have backChart (i : Nat) (hi : i<m) : highB (swapped.tapeA (signedRulerAddress swapped.headA .right i))=decide (i+1=m) := by
    rw [backAddr i hi]
    change highB (tailOut.tapeB (signedRulerAddress c.headB .left (m-1-i)))=_
    rw [tailPose]
    exact (mirror _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have backOwnA (i : Nat) (hi : i<m) : ownsB (signedRulerAddress swapped.headA .right i) := by
    rw [backAddr i hi]
    exact leaseB _ (by omega)
  have backOwnB (i : Nat) (_ : i≤(if false then m else m-1)) : ownsA (signedRulerAddress swapped.headB .stay i) := by
    change ownsA (signedRulerAddress tailOut.headA .stay i)
    rw [tailPose]
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using leaseA (width-1) (Nat.sub_le _ _)
  obtain ⟨backEarly,backEnd,backVisits⟩:=signedRulerDriveRun highB .right .stay false swapped m mp rfl
    backChart ownsB ownsA backOwnA backOwnB
  have coupled (t : Nat) : run back backSeed t=rulerSwapCfg (run backRaw swapped t) := rulerSwapRun backRaw swapped t
  have second : ReadOnlyBankRun back backSeed m 1 (c.headA+Int.ofNat (width-1)) c.headB ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht bad
      rw [coupled t,backEarly t ht] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · rw [coupled m,backEnd]
      change (⟨1,tailOut.tapeA,tailOut.tapeB,signedRulerAddress tailOut.headA .stay (m-1),
        signedRulerAddress swapped.headA .right (m-1)⟩ : Configuration 2 a b)=_
      rw [backAddr (m-1) (by omega),Nat.sub_self,tailPose]
      simp only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.ofNat_eq_natCast,Int.natCast_zero,Int.mul_zero,Int.add_zero]
      have aTape : backSeed.tapeA=mid.tapeA := by
        change tailOut.tapeA=mid.tapeA
        rw [tailPose]
      have bTape : backSeed.tapeB=c.tapeB := by
        change tailOut.tapeB=c.tapeB
        rw [tailPose]
      rw [aTape,bTape]
    · intro t ht
      rw [coupled t]
      exact ⟨(backVisits t ht).2,(backVisits t ht).1⟩
  exact ⟨first,second⟩

end TwoTapes.Physical.Preparation
