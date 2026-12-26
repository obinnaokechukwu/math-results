module
public import WindowTexActualLateCodeThreeSelectedBanksMaterial
public import WindowTexOriginalLateDirectResetActuallyReauthorsRecordEndpoint
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected code3 prepare15 from true reached nonfirst
whole/short reauthor, not an assumed prepared record. The current
raw old word is preserved globally; the physically authored outer
endpoint is then exactly at 4m, with heads at record-high/short-high. -/
theorem texActualLateCodeThreeSelectedPrepareMeasuredMaterial {p a b r k g raw:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (K m:Nat) (room:8≤K) (mp:0<m) (Bc B0:Int) (atB:c.headB=Bc)
    (align:B0+Int.ofNat (m-1)=Bc-2)
    (wholeLo:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (wholeHi:∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
       (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=K*m))
    (shortChart:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i);
      shortLoB (F.oldWord w)=decide (i=0) ∧ shortHiB (F.oldWord w)=decide (i+1=m))
    (ownsA ownsB grant:Int→Prop)
    (lease:∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park:ownsB c.headB) (cross:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (shortLease:∀ i<m,ownsB (B0+Int.ofNat i)) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let seed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let R:=run C.prepared seed
    let paid:=(K*m+K*m+2)+(4*m+2)
    let y:=R paid
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let old:=fun w=>stationaryTaggedSlotOld hp (V w)
    (∀ t<paid,(R t).state≠14) ∧ y.state=14 ∧ y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=Bc-2 ∧ y.tapeB=c.tapeB ∧
    (∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat i))=
      if i+1=4*m+1 then (1:Fin 2) else 0) ∧
    (∀ z,old (y.tapeA z)=old (c.tapeA z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro C seed R paid y V old
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
  let high:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let put:=texOriginalLateDirectActualResetPut (h:=TexActualDetectorDeepRawA a) hp filler
  let clear:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 0
  let mark:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 1
  let read:=fun w:Fin (TexActualSuccessShiftA p a)=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
  have keep (w:Fin (TexActualSuccessShiftA p a)) : old (put w)=old w :=
    (texOriginalLateDirectActualResetPutFields hp filler w).1
  have holdLow (w:Fin (TexActualSuccessShiftA p a)) : low (put w)=low w := by
    have a:= (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp (put w)).1
    have b:= (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp w).1
    have navEq:nav (put w)=nav w :=
      a.symm.trans ((congrArg (texActualLateCodeThreeOldNavMaterial hN hw ha hA) (keep w)).trans b)
    unfold low
    rw [navEq]
  have clearKeep (w:Fin (TexActualSuccessShiftA p a)) : old (clear w)=old w :=
    (texOriginalLateDirectActualRecordEdgePutFields hp 0 w).1
  have markKeep (w:Fin (TexActualSuccessShiftA p a)) : old (mark w)=old w :=
    (texOriginalLateDirectActualRecordEdgePutFields hp 1 w).1
  have clearRead (w:Fin (TexActualSuccessShiftA p a)) : read (clear w)=false := by
    exact (congrArg (fun z:Fin 2=>decide (z=1)) (texOriginalLateDirectActualRecordEdgePutFields hp 0 w).2.2).trans (by decide)
  have markRead (w:Fin (TexActualSuccessShiftA p a)) : read (mark w)=true := by
    exact (congrArg (fun z:Fin 2=>decide (z=1)) (texOriginalLateDirectActualRecordEdgePutFields hp 1 w).2.2).trans (by decide)
  have kp:0<K := by omega
  have width:0<K*m := Nat.mul_pos kp mp
  have slot (i:Nat) (hi:i≤4*m) : ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i) := by
    have le:8*m≤K*m := Nat.mul_le_mul_right m room
    exact lease i (by omega)
  obtain ⟨_,early,hit,headA,headB,heldB,marks,kept,visits⟩:=
    texOriginalLateDirectResetActuallyReauthorsRecordEndpoint low high put old keep holdLow c entry Bc atB
      (K*m) width wholeHi wholeLo ownsA ownsB grant lease park cross m mp B0 align
      (fun w=>shortLoB (F.oldWord w)) (fun w=>shortHiB (F.oldWord w)) shortChart
      clear mark read clearRead markRead clearKeep markKeep slot shortLease
  refine ⟨early,hit,headA,headB.trans align,heldB,?_,kept,visits⟩
  intro i hi
  have q:=marks i (by omega)
  change decide (stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat i))=(1:Fin 2))=decide (i=4*m) at q
  by_cases h:i=4*m
  · have yes:=of_decide_eq_true (q.trans (decide_eq_true h))
    simpa [h] using yes
  · have no:=of_decide_eq_false (q.trans (decide_eq_false h))
    apply Fin.ext
    have bound:=(stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat i))).isLt
    have neq:(stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat i))).val≠1 :=
      fun e=>no (Fin.ext e)
    simp only [ite_eq_right (show ¬ i+1=4*m+1 by omega)]
    omega

end TwoTapes.Physical.Preparation
