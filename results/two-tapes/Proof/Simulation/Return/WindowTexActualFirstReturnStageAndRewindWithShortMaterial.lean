module
public import WindowTexActualFirstReturnStageAndRewindMaterial
public import WindowTexActualFirstReturnShortCapPutMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same exact stage and rewind, exporting the selected short
word already preserved by the actual compact old-word equality. -/
theorem texActualFirstReturnStageAndRewindWithShortMeasuredMaterial {a b p r : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (token last : Fin (r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (e n : Nat) (positive : 0<n)
    (header : ∀ i<e,token (c.tapeB (c.headB+Int.ofNat i))=true ∧
      last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e))
    (zeroToken : e=0→token (c.tapeB c.headB)=false)
    (recordEnd : ∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))=(if i+1=n then 1 else 0))
    (lowChart : ∀ i<n,rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i)))))=decide (i=0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (park : ownsA c.headA)
    (headerLease : ∀ i≤e,ownsB (c.headB+Int.ofNat i))
    (recordLease : ∀ i<n,ownsB (c.headB+Int.ofNat e+Int.ofNat i)) :
    let lowA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let T:=texActualFirstReturnStageAndRewindTableMaterial (a:=a) hp hd hh hr gr token last lowA
    let R:=run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let paid:=(if e=0 then 1 else e)+n+n
    let out:=R paid
    let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
    TexOriginalMeasuredWriteBank T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode (2+2) 1 ∧ out.headA=c.headA ∧ out.headB=c.headB+Int.ofNat e ∧ out.tapeB=c.tapeB ∧
    (∀ i<n,stationaryTaggedSlotData hp (projectA (out.tapeA (c.headA+Int.ofNat i)))=
      texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))) ∧
    (∀ i<n,stationaryTaggedSlotLast (projectA (out.tapeA (c.headA+Int.ofNat i)))=(if i+1=n then 1 else 0)) ∧
    (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(out.tapeA z≠c.tapeA z)→writesA z) ∧
    (∀ z,texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) := by
  intro lowA T R paid out projectA
  let A:=2*TexSelectedAllocatorFullA p a
  let D:=r*TexOriginalSharedFrameB p b
  let inlet:=texActualFirstReturnChildRecordInletTableMaterial (a:=A) token last
  let stage:=texActualFirstReturnSourceStageOuterTableMaterial hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp)
    (texActualFirstReturnBDataMaterial hp hd hh hr gr) (texActualFirstReturnBEndMaterial hd hh hr gr)
  let copySeed : Configuration 2 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat e⟩
  let copyOut:=run stage copySeed n
  let inletPaid:=if e=0 then 1 else e
  let inletOut : Configuration 2 A D:=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat e⟩
  have inletRun :=texActualFirstReturnChildRecordInletMeasuredMaterial token last c entry e header zeroToken ownsA ownsB park headerLease
  have copyRun:=texActualFirstReturnSelectedSourceStageMeasuredMaterial hp ha0 hN hw ha hA hd hh hr gr copySeed n positive rfl
    recordEnd ownsA ownsB writesA leaseA recordLease
  obtain ⟨copyEarly,copyDone,copyFrames⟩:=copyRun
  obtain ⟨haEnd,hbEnd,_ownA,_ownB,heldB,data,edge,oldWord,outer,_outside,grant,fields⟩:=copyFrames n le_rfl
  have idx : min n (n-1)=n-1 := Nat.min_eq_right (Nat.sub_le _ _)
  have actualA : copyOut.headA=c.headA+Int.ofNat (n-1) := by rw [←idx]; exact haEnd
  have actualB : copyOut.headB=c.headB+Int.ofNat e+Int.ofNat (n-1) := by rw [←idx]; exact hbEnd
  have copyBank : TexOriginalMeasuredWriteBank stage copySeed n copyOut ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · intro t ht eq
      have state : (run stage copySeed t).state=0 := copyEarly t ht
      have done : copyOut.state=1 := copyDone
      rw [state,done] at eq
      exact (by decide : (0:Fin 2)≠1) eq
    · intro t ht
      have frame:=copyFrames t ht
      exact ⟨frame.2.2.1,frame.2.2.2.1⟩
  have inletBank : TexOriginalMeasuredWriteBank inlet c inletPaid inletOut ownsA ownsB :=
    ⟨inletRun.1,inletRun.2.1,inletRun.2.2⟩
  let pre:=phaseSpliceTable inlet stage 1 0
  let preOut:=phaseSpliceNewCfg 2 copyOut
  have preBank : TexOriginalMeasuredWriteBank pre (phaseSpliceOldCfg 2 c) (inletPaid+n) preOut ownsA ownsB :=
    texOriginalMeasuredWriteBankAppend inlet stage c inletOut 0 copyOut inletPaid n positive ownsA ownsB inletBank copyBank
  let revSeed:=phaseSpliceView (0:Fin 2) preOut
  have reverseChart (i : Nat) (hi : i<n) : lowA (revSeed.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change lowA (copyOut.tapeA (c.headA+Int.ofNat i))=_
    have hold:=(fields (c.headA+Int.ofNat i)).1
    rw [show lowA (copyOut.tapeA (c.headA+Int.ofNat i))=lowA (c.tapeA (c.headA+Int.ofNat i)) from congrArg (fun w=>rulerLowBit (unitRulerBits w)) hold]
    exact lowChart i hi
  have reverse:=texActualFirstReturnRecordStageReverseMeasuredMaterial lowA revSeed rfl c.headA (c.headB+Int.ofNat e)
    n positive actualA actualB reverseChart ownsA ownsB (fun i hi=>(leaseA i hi).1) recordLease
  let back:=signedRulerDriveTable (b:=D) lowA .left .left false
  let finish : Configuration 2 A D:=⟨1,copyOut.tapeA,copyOut.tapeB,c.headA,c.headB+Int.ofNat e⟩
  have reverseBank : TexOriginalMeasuredWriteBank back revSeed n finish ownsA ownsB :=
    ⟨reverse.1,reverse.2.1,reverse.2.2⟩
  have terminal : preOut.state=phaseSpliceNewMode 2 1 := congrArg (phaseSpliceNewMode 2) copyDone
  have joined:=texOriginalMeasuredWriteBankAppend pre back (phaseSpliceOldCfg 2 c) preOut 0 finish
    (inletPaid+n) n positive ownsA ownsB preBank reverseBank
  have joint : TexOriginalMeasuredWriteBank T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) paid
      (phaseSpliceNewCfg (2+2) finish) ownsA ownsB := by
    have tableEq : T=phaseSpliceTable pre back (phaseSpliceNewMode 2 1) 0 := rfl
    have timeEq : paid=inletPaid+n+n := rfl
    rw [tableEq,timeEq]
    rw [terminal] at joined
    exact joined
  have endpoint : out=phaseSpliceNewCfg (2+2) finish := joint.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact endpoint.symm ▸ joint
  · exact congrArg Configuration.state endpoint
  · exact congrArg Configuration.headA endpoint
  · exact congrArg Configuration.headB endpoint
  · exact (congrArg Configuration.tapeB endpoint).trans heldB
  · intro i hi
    rw [endpoint]
    exact data i hi
  · intro i hi
    rw [endpoint]
    exact edge i hi
  · intro z
    rw [endpoint]
    exact fields z
  · intro z
    rw [endpoint]
    exact outer z
  · intro z diff
    apply grant z
    intro eq
    apply diff
    rw [endpoint]
    exact eq
  · intro z
    rw [endpoint]
    exact texActualFirstReturnStageShortHeldMaterial hp hN hw ha hA _ _ (oldWord z)

end TwoTapes.Physical.Preparation
