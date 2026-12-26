module
public import WindowTexOriginalActualActiveStageFarCap
public import WindowTexActualRetainedCapturesAndRewindsMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original 28-state inclusive slot-one cap: use the native
actual selected far cap 26 and the genuine allocated A1
origin reader for its two-state rewind. Same six reflected
pairs plus one inclusive paid author, no artificial tick. -/
def texActualSelectedSlotOneInclusiveCapTableMaterial {p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (highB lowB : Fin b→Bool) : Table 28 (TexActualSuccessShiftA p a) b :=
  let clear:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
  let mark:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
  let far:=phaseSpliceTable clear mark (23:Fin 24) (0:Fin 2)
  let rewind:=signedRulerDriveTable (b:=b) (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false
  phaseSpliceTable far rewind (25:Fin 26) (0:Fin 2)

/-- Exact measured inclusive 6m+1 window cap and A1 return:
native original far cap keeps all inner A words, hence the
actual allocated origin is still the same. Rewind reads that
true field and returns both physical heads at price 18m+2. -/
theorem texActualSelectedSlotOneInclusiveCapMeasuredMaterial {p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (highB lowB : Fin b→Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i)
      highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (origin : ∀ i≤6*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i))
    (grant : ∀ i≤6*m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texActualSelectedSlotOneInclusiveCapTableMaterial h0 hN hw ha hA hp highB lowB
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c))
    let paid:=18*m+2
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 27 ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) := by
  intro T seed paid y
  let clear:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB 5
  let mark:=texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
  let far:=phaseSpliceTable clear mark (23:Fin 24) (0:Fin 2)
  let farSeed:=phaseSpliceOldCfg 2 (texFixedForwardPairSeed 5 c)
  let farPaid:=6*(m+m)+1
  let mid:=run far farSeed farPaid
  let originRead:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
  let rewind:=signedRulerDriveTable (b:=b) originRead .left .stay false
  let next:=phaseSpliceView (0:Fin 2) mid
  let rewPaid:=6*m+1
  obtain ⟨early,hit,atA,atB,heldB,caps,oldA,outside,visits⟩:=
    texOriginalActualActiveStageFarCap highB lowB c m mp entry chart ownsA ownsB writesA leaseA grant leaseB
  have farCut : TexEpochMeasuredBankCut far farSeed farPaid 25 ownsA ownsB := ⟨early,hit,visits⟩
  have atHigh : next.headA=c.headA+Int.ofNat (rewPaid-1) := by
    change mid.headA=c.headA+Int.ofNat (6*m+1-1)
    rw [Nat.add_sub_cancel]
    exact atA
  have nextOrigin (i : Nat) (hi : i<rewPaid) : originRead (next.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change originRead (mid.tapeA (c.headA+Int.ofNat i))=_
    unfold originRead texActualRetainedOriginReadMaterial texActualMovingStageNavReadMaterial
    have raw : stationarySlotOld (by decide : 0<2) (mid.tapeA (c.headA+Int.ofNat i))=
        stationarySlotOld (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i)) := oldA _
    rw [raw]
    exact origin i (by change i<6*m+1 at hi; omega)
  have nextB : next.headB=c.headB := atB
  have park : ownsB next.headB := by
    rw [nextB]
    simpa only [signedRulerAddress,Int.ofNat_eq_natCast,Int.natCast_zero,Int.mul_zero,Int.add_zero] using leaseB 0 mp
  have rew:=shortARulerRewind originRead next c.headA rewPaid (by change 0<6*m+1; omega) rfl
    atHigh nextOrigin ownsA ownsB (fun i hi=>leaseA i (by change i<6*m+1 at hi; omega)) park
  have rewCut : TexEpochMeasuredBankCut rewind next rewPaid 1 ownsA ownsB :=
    ⟨rew.1,congrArg Configuration.state rew.2.1,rew.2.2⟩
  obtain ⟨whole,final⟩:=texEpochMeasuredBankAppend far rewind farSeed farPaid rewPaid 25 0 1 ownsA ownsB farCut rewCut
    (by change 0<6*m+1; omega)
  have bill : paid=farPaid+rewPaid := by
    change 18*m+2=6*(m+m)+1+(6*m+1)
    omega
  have endEq : y=⟨27,mid.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change run (phaseSpliceTable far rewind (25:Fin 26) (0:Fin 2)) (phaseSpliceOldCfg 2 farSeed) paid=_
    rw [bill,final,rew.2.1]
    have tb : next.tapeB=c.tapeB := heldB
    rw [tb,nextB]
    rfl
  have stop : phaseSpliceNewMode 26 (1:Fin 2)=(27:Fin 28) := by decide
  rw [stop] at whole
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [bill]
    exact whole
  · exact congrArg Configuration.headA endEq
  · exact congrArg Configuration.headB endEq
  · exact congrArg Configuration.tapeB endEq
  · intro i hi
    rw [endEq]
    exact caps i hi
  · intro z
    rw [endEq]
    exact oldA z
  · intro z away
    rw [endEq]
    exact outside z away

end TwoTapes.Physical.Preparation
