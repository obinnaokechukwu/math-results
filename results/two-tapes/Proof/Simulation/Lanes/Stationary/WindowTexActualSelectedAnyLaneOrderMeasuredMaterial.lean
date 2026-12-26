module
public import WindowTexActualSelectedAllLanePhysicalComponentsMaterial
public import WindowTexActualFirstChildOrderTemplateMeasuredMaterial
public import WindowTexActualFirstChildOrderTemplateCustodyMaterial
public import WindowTexActualSelectedFirstOrderMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual local comparator for any fixed logical lane. Its chart
is the true entry cue and returned mark of that lane, preserved from
the same first-child writeback by prior lane-specific physical field
custody. Unlike repeating the first-child wrapper, no second child
witness is selected. The same actual native measured thirteen-row
table is used, with all B and other logical A fields protected. -/
theorem texActualSelectedAnyLaneOrderMeasuredMaterial {a b p h k g : Nat}
    (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (c : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (start : c.state=0) (Dp : Int) (atDp : c.headB=Dp)
    (L m q0 : Nat) (mp : 0<m) (fit : m≤L) (qCap : q0≤4*L)
    (ownsA ownsB writesA : Int→Prop) :
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
    let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
    let p0:=2*L
    let used:=if q0<p0 then p0-q0 else q0-p0
    used≤m →
    (∀ i≤max p0 q0,enter (c.tapeB (Dp+Int.ofNat i))=decide (i=p0) ∧
      returned (c.tapeB (Dp+Int.ofNat i))=decide (i=q0)) →
    (∀ i<m,F.cap (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) →
    (∀ i<m,ownsA (c.headA+Int.ofNat i)) →
    (∀ i≤4*L,ownsB (Dp+Int.ofNat i)) →
    (∀ i<m,writesA (c.headA+Int.ofNat i)) →
    let T:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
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
  intro gr data returned enter F p0 used usedCap chart cap readA readB grant T pre paid R out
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
