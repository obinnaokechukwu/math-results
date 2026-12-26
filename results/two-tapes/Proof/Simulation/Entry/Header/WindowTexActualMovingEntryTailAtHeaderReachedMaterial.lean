module
public import WindowTexOriginalActualMovingChildDepositAndRecordReturn
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingEntryTailTablesMaterial
public import WindowTexActualMovingEntryTailZeroMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive moving child entry, using the genuine current
reinstalled local child header. The returned head moves from
record start C to actual first-token Bc on a paid physical
reverse scan. No A donor is required, and B record data are held. -/
theorem texOriginalActualMovingPositiveChildEntry {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (Bc : Int) (e : Nat) (ep : 0<e) (atC : c.headB=Bc+Int.ofNat e)
    (first : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (header : ∀ i<e,first (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (backLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) :
    let copy:=texOriginalActualMovingWholeChildDepositTable hp hd hh hr hg D E slotLow
    let A:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
    let B:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg)
    let rewind:=phaseSpliceTable A B (1:Fin 2) (0:Fin 2)
    let old:=phaseSpliceTable copy rewind (1:Fin 2) (0:Fin 4)
    let back:=phaseSpliceTable (texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) first) (1:Fin 2) (0:Fin 2)
    let T:=phaseSpliceTable old back (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 4)
    let n:=4*m+1
    let x:=run copy c n
    let prefixPaid:=n+(n+n)
    let paid:=prefixPaid+(1+e)
    let R:=run T (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c))
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) ∧
    y=⟨phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2)),c.tapeA,x.tapeB,c.headA,Bc⟩ ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))) j=
      texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) j) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (y.tapeB (c.headB+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))))))=if i=4*m then (1:Fin 2) else 0) ∧
    (∀ i≤4*m,let raw:=stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i));
      let old:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i));
      unitRulerBits raw=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr raw)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr raw))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) ∧
    (∀ z,(∀ i≤4*m,z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro copy A B rewind old back T n x prefixPaid paid R y
  obtain ⟨oldEarly,oldEnd,columns,record,guides,ends,fields,off,visits⟩ :=
    texOriginalActualMovingChildDepositAndRecordReturn hp hd hh hr hg D E slotLow c entry m cap low ownsA ownsB writesB leaseA leaseB
  let oldStop := run old (phaseSpliceOldCfg 4 c) prefixPaid
  have oldExact : oldStop=⟨phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)),c.tapeA,x.tapeB,c.headA,c.headB⟩ := oldEnd
  have oldMeasured : TexOriginalMeasuredWriteBank old (phaseSpliceOldCfg 4 c) prefixPaid oldStop ownsA ownsB := by
    refine ⟨?_,rfl,visits⟩
    rw [congrArg Configuration.state oldExact]
    exact oldEarly
  let z := phaseSpliceView (0:Fin 2) oldStop
  have zB : z.headB=Bc+Int.ofNat e := (congrArg Configuration.headB oldExact).trans atC
  have zA : z.headA=c.headA := by
    change oldStop.headA=c.headA
    rw [oldExact]
  have headNow (i : Nat) (hi : i<e) : first (z.tapeB (Bc+Int.ofNat i))=decide (i=0) := by
    change first (oldStop.tapeB (Bc+Int.ofNat i))=_
    rw [off _]
    · exact header i hi
    · intro j hj eq
      rw [atC] at eq
      have lt : Int.ofNat i<Int.ofNat e := Int.ofNat_lt.mpr hi
      have nn : 0≤Int.ofNat j := Int.natCast_nonneg j
      omega
  have park : ownsA z.headA := by rw [zA]; simpa using leaseA 0 (Nat.zero_le _)
  have second:=texOriginalActualMovingPositiveHeaderRewind first z rfl Bc e ep zB headNow ownsA ownsB park backLease
  let finish : Configuration 4 (TexActualSuccessShiftA p a) _ :=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),oldStop.tapeA,oldStop.tapeB,oldStop.headA,Bc⟩
  have measured : TexOriginalMeasuredWriteBank back (phaseSpliceView (0:Fin 4) oldStop) (1+e) finish ownsA ownsB :=
    ⟨second.1,second.2.1,second.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend old back (phaseSpliceOldCfg 4 c) oldStop (0:Fin 4) finish prefixPaid (1+e)
    (by omega) ownsA ownsB oldMeasured measured
  rw [congrArg Configuration.state oldExact] at joined
  have endExact : y=phaseSpliceNewCfg 6 finish := joined.atStop
  refine ⟨joined.first,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [endExact]; unfold finish; rw [oldExact]; rfl
  · intro i hi j; rw [endExact]; exact columns i hi j
  · intro i hi; rw [endExact]; exact record i hi
  · intro i hi j; rw [endExact]; exact guides i hi j
  · intro i hi; rw [endExact]; exact ends i hi
  · intro i hi; rw [endExact]; exact fields i hi
  · intro z away; rw [endExact]; exact off z away

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual native literal moving-entry measured tail, with all
physical raw fields and independently authored record endpoints.
No separate execution or measured clock. -/
theorem texActualMovingEntryTailPositiveMeasuredMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (Bc : Int) (e : Nat) (ep : 0<e) (atC : c.headB=Bc+Int.ofNat e)
    (first : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (header : ∀ i<e,first (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (backLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) :
    let T:=texOriginalActualMovingEntryTailPositiveTable hp hd hh hr hg D E slotLow first
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c)
    let n:=4*m+1
    let paid:=n+(n+n)+(1+e)
    let stop:=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))
    TexOriginalMovingEntryTail hp hd hh hr hg D E T seed (fun w j=>texEpochIncomingSlotDatum hp E w j) m Bc paid stop ownsA ownsB :=by
  intro T seed n paid stop
  obtain ⟨early,hit,columns,left,guides,ends,raw,off,visits⟩:=
    texOriginalActualMovingPositiveChildEntry hp hd hh hr hg D E slotLow c entry m cap low Bc e ep atC first header ownsA ownsB writesB leaseA leaseB backLease
  have endpoint:(run T seed paid).state=stop:=congrArg Configuration.state hit
  have a:(run T seed paid).headA=seed.headA:=by
    have h:=congrArg Configuration.headA hit
    exact h
  have b:(run T seed paid).headB=Bc:=congrArg Configuration.headB hit
  have tapeA:(run T seed paid).tapeA=seed.tapeA:=by
    have h:=congrArg Configuration.tapeA hit
    exact h
  exact ⟨early,endpoint,a,b,tapeA,columns,left,guides,ends,raw,off,visits⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine attained physical readback of the current sibling
header is followed by its actual local positive or zero deposit
tail. Both candidate views denote the same picked configuration;
only the measured branch indicated by the real header is used. -/
theorem texActualMovingEntryTailAtHeaderReachedMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (slotLow:Fin (TexActualSuccessShiftA p a)→Bool)
    (picked:Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (m e:Nat) (Bc:Int)
    (first:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (ownsA ownsB writesB:Int→Prop)
    (pose:picked.headB=Bc+Int.ofNat e)
    (cap:∀ i≤4*m,texEpochSlotOneWindowCap (picked.tapeA (picked.headA+Int.ofNat i))=decide (i=4*m))
    (low:∀ i≤4*m,slotLow (picked.tapeA (picked.headA+Int.ofNat i))=decide (i=0))
    (header:∀ i<e,first (picked.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (leaseA:∀ i≤4*m,ownsA (picked.headA+Int.ofNat i))
    (leaseB:∀ i≤4*m,ownsB (picked.headB+Int.ofNat i)∧writesB (picked.headB+Int.ofNat i))
    (headerLease:∀ i≤e,ownsB (Bc+Int.ofNat i)) :
    let n:=4*m+1
    let tailPaid:=n+(n+n)+(if e=0 then 0 else 1+e)
    let _base:=phaseSpliceView (0:Fin 2) picked
    let pos:=texOriginalActualMovingEntryTailPositiveTable hp hd hh hr hg D E slotLow first
    let neg:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
    let pSeed:=phaseSpliceView (0:Fin 10) picked
    let nSeed:=phaseSpliceView (0:Fin 6) picked
    let pStop:=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))
    let nStop:=phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    (0<e → TexOriginalMovingEntryTail hp hd hh hr hg D E pos pSeed (fun w j=>texEpochIncomingSlotDatum hp E w j)
      m Bc tailPaid pStop ownsA ownsB) ∧
    (e=0 → TexOriginalMovingEntryTail hp hd hh hr hg D E neg nSeed (fun w j=>texEpochIncomingSlotDatum hp E w j)
      m Bc tailPaid nStop ownsA ownsB) :=by
  intro n tailPaid base pos neg pSeed nSeed pStop nStop
  constructor
  · intro ep
    have same:pSeed=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 base):=rfl
    have date:tailPaid=n+(n+n)+(1+e):=by dsimp only [tailPaid]; rw [ite_eq_right (by omega : e≠0)]
    rw [same,date]
    exact texActualMovingEntryTailPositiveMeasuredMaterial hp hd hh hr hg D E slotLow base rfl m cap low Bc e ep pose first header
      ownsA ownsB writesB leaseA leaseB headerLease
  · intro ez
    have same:nSeed=phaseSpliceOldCfg 4 base:=rfl
    have date:tailPaid=n+(n+n):=by dsimp only [tailPaid]; rw [ite_eq_left ez,Nat.add_zero]
    have atB:base.headB=Bc:=by change picked.headB=Bc; rw [pose,ez]; exact Int.add_zero _
    rw [same,date,←atB]
    exact texActualMovingEntryTailZeroMeasuredMaterial hp hd hh hr hg D E slotLow base rfl m cap low ownsA ownsB writesB leaseA leaseB

end TwoTapes.Physical.Preparation
