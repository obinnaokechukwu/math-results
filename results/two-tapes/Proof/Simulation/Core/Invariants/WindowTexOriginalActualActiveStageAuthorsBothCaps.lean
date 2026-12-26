module
public import WindowTexOriginalActualActiveStageMarkNear
public import WindowTexOriginalActualActiveStageFarCap
public import WindowTexActualSuccessShiftPrimitiveRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual whole active-slot stage author. Starting at Aj+m and
the real B short high, paint six reflected short strokes and
the far cap, physically return to true current slot low then
short high and one right, and paint the near cap. Fixed 34 modes;
only the true active stage [Aj+m,Aj+7m] is modified. Both markers
are actually authored; first m emitted prefix and every old field
are unchanged. -/
theorem texOriginalActualActiveStageAuthorsBothCaps {p a b : Nat}
    (highB lowB : Fin b→Bool) (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (lowFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (Aj : Int) (m K : Nat) (mp : 0<m) (Kp : 8≤K) (atNear : c.headA=Aj+Int.ofNat m)
    (bChart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i)
      highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (shortChart : ∀ i<m,shortHigh (c.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let clear := texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
    let stamp := texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
    let first := phaseSpliceTable clear stamp (23:Fin 24) (0:Fin 2)
    let seekLow := signedRulerDriveTable (b:=b) slotLow .left .stay false
    let seekHigh := signedRulerDriveTable (b:=b) shortHigh .right .stay false
    let near := phaseSpliceTable (phaseSpliceTable seekLow seekHigh (1:Fin 2) (0:Fin 2))
      (texActualSuccessShiftLeaveARight (a:=TexActualSuccessShiftA p a) (b:=b))
      (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let middle := phaseSpliceTable first near (25:Fin 26) (0:Fin 6)
    let T := phaseSpliceTable middle stamp (phaseSpliceNewMode 26 (phaseSpliceNewMode 4 (1:Fin 2))) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c)))
    let paid := 6*(m+m)+1+(7*m+1+m+1)+1
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 32 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 32 (1:Fin 2) ∧
    y.headA=Aj+Int.ofNat m ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠Aj+Int.ofNat (m+i))→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ paid=20*m+4 := by
  intro clear stamp first seekLow seekHigh near middle T seed paid R y
  have capWidth : 8*m≤K*m := Nat.mul_le_mul_right m Kp
  have stageOwn (i : Nat) (hi : i≤6*m) : ownsA (c.headA+Int.ofNat i) := by
    rw [atNear,Int.add_assoc]
    change ownsA (Aj+Int.ofNat (m+i))
    exact wholeLease _ (by omega)
  have stageWrite (i : Nat) (hi : i≤6*m) : writesA (c.headA+Int.ofNat i) := by
    rw [atNear,Int.add_assoc]
    change writesA (Aj+Int.ofNat (m+i))
    exact stageGrant i hi
  let f := 6*(m+m)+1
  let d := 7*m+1+m+1
  let firstSeed := phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c)
  let far := run first firstSeed f
  obtain ⟨early,hit,atFar,bFar,rawB,capFar,rawA,outsideFar,visits⟩ :=
    texOriginalActualActiveStageFarCap highB lowB c m mp entry bChart ownsA ownsB writesA stageOwn stageWrite leaseB
  have farMeasured : TexOriginalMeasuredWriteBank first firstSeed f far ownsA ownsB := by
    refine ⟨?_,rfl,visits⟩
    change ∀ t<f,(run first firstSeed t).state≠(run first firstSeed f).state
    rw [hit]; exact early
  let x := phaseSpliceView (0:Fin 2) far
  have xA : x.headA=Aj+Int.ofNat (7*m) := by
    change far.headA=_
    rw [atFar,atNear]
    change Aj+(m:Int)+((6*m:Nat):Int)=Aj+((7*m:Nat):Int)
    omega
  have xB : x.headB=c.headB := bFar
  have lowNow (i : Nat) (hi : i≤7*m) : slotLow (x.tapeA (Aj+Int.ofNat i))=decide (i=0) :=
    (lowFactor _ _ (rawA _)).trans (lowChart i hi)
  have highNow (i : Nat) (hi : i<m) : shortHigh (x.tapeA (Aj+Int.ofNat i))=decide (i+1=m) :=
    (highFactor _ _ (rawA _)).trans (shortChart i hi)
  have nearRun := texOriginalActualActiveStageFindsNear slotLow shortHigh x rfl Aj m mp xA lowNow highNow
    ownsA ownsB (visits f le_rfl).2 (fun i hi=>wholeLease i (by omega))
  let mid : Configuration 6 (TexActualSuccessShiftA p a) b :=
    ⟨phaseSpliceNewMode 4 (1:Fin 2),far.tapeA,far.tapeB,Aj+Int.ofNat m,c.headB⟩
  have nearMeasured : TexOriginalMeasuredWriteBank near (phaseSpliceView (0:Fin 6) far) d mid ownsA ownsB := by
    have sameMid : mid=(⟨phaseSpliceNewMode 4 (1:Fin 2),far.tapeA,far.tapeB,Aj+Int.ofNat m,x.headB⟩ : Configuration 6 (TexActualSuccessShiftA p a) b) := by
      change (⟨phaseSpliceNewMode 4 (1:Fin 2),far.tapeA,far.tapeB,Aj+Int.ofNat m,c.headB⟩ : Configuration 6 (TexActualSuccessShiftA p a) b)=_
      rw [xB]
    refine ⟨?_,nearRun.2.1.trans sameMid.symm,nearRun.2.2⟩
    change ∀ t<d,(run near (phaseSpliceView (0:Fin 6) far) t).state≠phaseSpliceNewMode 4 (1:Fin 2)
    exact nearRun.1
  have join := texOriginalMeasuredWriteBankAppend first near firstSeed far (0:Fin 6) mid f d
    (by dsimp [d]; omega) ownsA ownsB farMeasured nearMeasured
  have farMode : far.state=25 := hit
  rw [farMode] at join
  let z := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 26 mid)
  have zCap (i : Nat) (hi : i≤6*m) : texEpochSlotOneWindowCap (z.tapeA (z.headA+Int.ofNat i))=decide (i=6*m) := by
    change texEpochSlotOneWindowCap (far.tapeA (Aj+Int.ofNat m+Int.ofNat i))=_
    rw [←atNear]
    exact capFar i hi
  have ownNear : ownsA z.headA := wholeLease m (by omega)
  have ownB : ownsB z.headB := by change ownsB c.headB; exact xB ▸ (visits f le_rfl).2
  obtain ⟨marked,mode,aEnd,bEnd,heldB,caps,oldRaw,outer,_⟩ :=
    texOriginalActualActiveStageMarkNear z rfl m mp zCap ownsA ownsB writesA ownNear ownB
      (by change writesA (Aj+Int.ofNat m); simpa only [Nat.add_zero] using stageGrant 0 (Nat.zero_le _))
  let finish := run stamp z 1
  have full := texOriginalMeasuredWriteBankAppend middle stamp (phaseSpliceOldCfg 6 firstSeed) (phaseSpliceNewCfg 26 mid)
    (0:Fin 2) finish (f+d) 1 (by decide) ownsA ownsB join marked
  have endExact : y=phaseSpliceNewCfg 32 finish := full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,full.visits,?_⟩
  · have h:=full.first
    rw [show (phaseSpliceNewCfg 32 finish).state=phaseSpliceNewMode 32 (1:Fin 2) from congrArg (phaseSpliceNewMode 32) mode] at h
    exact h
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 32) mode
  · rw [endExact]; exact aEnd
  · rw [endExact]; exact bEnd
  · rw [endExact]; exact heldB.trans rawB
  · intro i hi
    have address : Aj+Int.ofNat (m+i)=z.headA+Int.ofNat i := by
      change Aj+((m+i:Nat):Int)=Aj+(m:Int)+(i:Int)
      omega
    rw [endExact,address]
    exact caps i hi
  · intro v; rw [endExact]; exact (oldRaw v).trans (rawA v)
  · intro v hv
    rw [endExact]
    have nearNe : v≠z.headA := by
      change v≠Aj+Int.ofNat m
      simpa using hv 0 (Nat.zero_le _)
    exact (outer v nearNe).trans (outsideFar v (fun i hi=>by
      rw [atNear,Int.add_assoc]
      change v≠Aj+Int.ofNat (m+i)
      exact hv i hi))
  · dsimp [paid]; omega

end TwoTapes.Physical.Preparation
