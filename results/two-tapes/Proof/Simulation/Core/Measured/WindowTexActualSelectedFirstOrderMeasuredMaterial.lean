module
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualFirstChildOrderTemplateMeasuredMaterial
public import WindowTexActualFirstChildOrderTemplateCustodyMaterial
public import WindowTexActualFirstReturnedLanePhysicalChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected first-lane order/author on the actual reached
cue79 endpoint. The marked coordinate is derived from the same
strict child's virtual exit, actual selected data copied into the
real stationary subinterval, and exact raw exterior. The chosen
physical template uses genuine freshly restored short A high.
One literal 13-mode run, not separate synthesized states. -/
theorem texActualSelectedFirstOrderMeasuredMaterial {Q a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (cursor L m e : Nat) (mp : 0<m) (fit : m≤L) (Dp Bc : Int)
    (read : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Fin k→Bool)
    (child before : Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry logicalOut : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child before entry logicalOut rows)
    (c : Configuration 13 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (start : c.state=0) (atDp : c.headB=Dp)
    (ownsA ownsB writesA : Int→Prop) :
    let lane : Fin k:=⟨0,hk⟩
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
    (∀ w,marked w lane=returned w) →
    (∀ i≤4*L,returned (before.tapeB (Dp+Int.ofNat i))=decide (i=2*L)) →
    (∀ i<4*m+1,data (c.tapeB (Dleft+Int.ofNat i))=data (before.tapeB (Bc+Int.ofNat e+Int.ofNat i))) →
    (∀ z,(∀ i<4*m+1,z≠Dleft+Int.ofNat i) → stationarySlotOld gr (c.tapeB z)=stationarySlotOld gr (before.tapeB z)) →
    (∀ i<4*L+1,enter (c.tapeB (Dp+Int.ofNat i))=decide (i=2*L)) →
    (∀ i<m,F.cap (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) →
    (∀ i<m,ownsA (c.headA+Int.ofNat i)) →
    (∀ i≤4*L,ownsB (Dp+Int.ofNat i)) →
    (∀ i<m,writesA (c.headA+Int.ofNat i)) →
    let p0:=2*L
    let q0:=(Int.ofNat p0+logicalOut.head lane-entry.head lane).toNat
    let used:=if q0<p0 then p0-q0 else q0-p0
    let T:=texActualSelectedFirstOrderTableMaterial hk G hg hp ha hA hd hh hr E
    let pre:=max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)
    let paid:=pre+m
    let R:=run T c
    let out:=R paid
    (∀ t<paid,(R t).state≠8 ∧ (R t).state≠10 ∧ (R t).state≠12) ∧
    out.state=(if p0=q0 then (8:Fin 13) else if p0<q0 then 10 else 12) ∧ paid≤8*L ∧
    out.headA=c.headA+Int.ofNat (m-1) ∧ out.headB=Dp+Int.ofNat q0 ∧
    (∀ i<m,F.pref (out.tapeA (c.headA+Int.ofNat i))=decide (i<used) ∧ F.cap (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t,∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp ((R t).tapeA z)=
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (c.tapeA z)) ∧
    (∀ t,(R t).tapeB=c.tapeB) ∧
    (∀ j≠lane,∀ t z,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E ((R t).tapeA z) j=
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (c.tapeA z) j) ∧
    (∀ t z,(texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E ((R t).tapeA z) lane).1=
      (texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (c.tapeA z) lane).1) ∧
    (∀ z,out.tapeA z≠c.tapeA z → writesA z) := by
  intro lane gr data returned enter Dleft F markedFactor parentMarks written rawExterior cues cap readA readB grant
    p0 q0 used T pre paid R out
  obtain ⟨qBound,usedBound,chart⟩:=
    texActualFirstReturnedLanePhysicalChartsMaterial hp hd hh hr hg G E lane source cursor L m e fit Dp Bc read marked
      child before entry logicalOut rows exit c.tapeB markedFactor parentMarks written rawExterior cues
  have qCap : q0≤4*L := qBound
  have usedCap : used≤m := usedBound
  have maxBound : max p0 q0≤4*L := Nat.max_le.mpr ⟨by dsimp [p0]; omega,qCap⟩
  have ownB (j : Nat) (hj : j≤max p0 q0) : ownsB (Dp+Int.ofNat j) := readB j (hj.trans maxBound)
  obtain ⟨early,mode,atA,atB,_heldB,ink,visits,writeGrant⟩:=
    texActualFirstChildOrderTemplateMeasuredMaterial F enter returned c Dp p0 q0 m used
      mp usedCap start atDp rfl chart cap ownsA ownsB writesA readA ownB grant
  have exactMode : out.state=(if p0=q0 then (8:Fin 13) else if p0<q0 then 10 else 12) := by
    rw [show out.state=texActualFirstChildTemplateModeMaterial (texActualFirstChildOrderedTerminalMaterial p0 q0) 2 from mode]
    unfold texActualFirstChildOrderedTerminalMaterial
    by_cases eq : p0=q0
    · simp only [ite_eq_left eq]
      rfl
    · by_cases pos : p0<q0
      · simp only [ite_eq_right eq,ite_eq_left pos]
        rfl
      · simp only [ite_eq_right eq,ite_eq_right pos]
        rfl
  have lp : 0<L := by omega
  have backCap : (if p0<q0 then q0-p0+1 else 0)≤m+1 := by
    by_cases pos : p0<q0
    · rw [ite_eq_left pos]
      have bound : q0-p0≤m := by unfold used at usedCap; rw [ite_eq_right (by omega : ¬q0<p0)] at usedCap; exact usedCap
      omega
    · rw [ite_eq_right pos]
      omega
  have clockCap : paid≤8*L := by
    change max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)+m≤_
    omega
  have safe := texActualFirstChildOrderTemplateCustodyMaterial F enter returned
    (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp)
    (fun reverse=>(texActualFirstChildTemplateLensRowsMaterial hp ha hA E lane returned reverse).1)
  have all := texRepaintRunAllPrefixCustody _ T safe c
  refine ⟨early,exactMode,clockCap,atA,atB,?_,visits,fun t=>(all t).1,fun t=>(all t).2,?_,?_,writeGrant⟩
  · intro i hi
    exact ⟨(ink i hi).1,(ink i hi).2.1⟩
  · intro j ne t z
    have safeOther:=texActualFirstChildOrderTemplateCustodyMaterial F enter returned
      (fun w=>texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w j)
      (fun reverse=>(texActualFirstChildTemplateLensRowsMaterial hp ha hA E lane returned reverse).2.1 j ne)
    exact (texRepaintRunAllPrefixCustody _ T safeOther c t).1 z
  · intro t z
    have safeGlyph:=texActualFirstChildOrderTemplateCustodyMaterial F enter returned
      (fun w=>(texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane).1)
      (fun reverse=>(texActualFirstChildTemplateLensRowsMaterial hp ha hA E lane returned reverse).2.2)
    exact (texRepaintRunAllPrefixCustody _ T safeGlyph c t).1 z

end TwoTapes.Physical.Preparation
