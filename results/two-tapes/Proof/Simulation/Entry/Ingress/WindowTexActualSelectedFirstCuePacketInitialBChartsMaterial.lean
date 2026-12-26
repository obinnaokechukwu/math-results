module
public import WindowTexActualSelectedFirstCueParentPacketMaterial
public import WindowTexActualSelectedFirstCueLocalBindingMaterial
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualFirstReturnedLanePhysicalChartsMaterial
public import WindowTexActualFirstReflectShortBChartMaterial
public import WindowTexActualSelectedIncoming24TableMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual attained cue-only all-lane B chart from the literal same local physical binding and one strict child virtual exit; same native actual proof and no future first-lane output. -/
theorem texActualSelectedFirstCuePacketInitialBChartsMaterial {q a b p h k g u v : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (D : (Fin (k+1)→Bool)≃Fin h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (blocksEq : blocks=k+10) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode : Fin q)
    (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    pack.cue.headA=A1 ∧ pack.cue.headB=Dp ∧
    (∀ l,qAt l≤4*L ∧ (if qAt l<2*L then 2*L-qAt l else qAt l-2*L)≤m) ∧
    (∀ l : Fin k,∀ i≤max (2*L) (qAt l),texEpochLaneGuideRead D hg (pack.cue.tapeB (Dp+Int.ofNat i)) l.castSucc=decide (i=2*L) ∧
      texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=qAt l)) ∧
    (∀ z,Dp≤z→z≤Bc-2→texEpochMirrorHighMarker D hg (pack.cue.tapeB z)=decide (z=Bc-2)) ∧
    (∀ z,W≤z→z<Bc-2→texEpochRecordLeftRead hg (pack.cue.tapeB z)=decide (z=W)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (pack.cue.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (pack.cue.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m)) :=by
  subst blocks
  intro L e m Dp W Bc B0 qAt markedFactor binding
  let c:=phaseSpliceView (0:Fin 3) pack.reset
  have actual:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk D hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl
    s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  unfold TexActualSelectedFirstCueLocalBindingMaterial at binding
  obtain ⟨sameB,_sameA,headA,headB⟩:=binding
  obtain ⟨_,_,_,_,cueA,cueB,written,cues,extra,mirror,_,_,_,_,_,_,_,_,rawExterior⟩:=actual
  have realA : pack.cue.headA=A1:=headA.trans (cueA.trans pack.resetA)
  have realB : pack.cue.headB=Dp:=headB.trans cueB
  have mp : 0<m:=Nat.two_pow_pos _
  have fit : m≤L:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le s (texShortScale s))
  have layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m):=rfl
  obtain ⟨_,_,_,_,_,_,_,columns,_ends,resetShort,rawHeld,_aRect,_bRect⟩:=pack.inputCue
  let gr:=texEpochRecordGuidePos hg
  let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
  have allCharts (l : Fin k) : qAt l≤4*L ∧ (if qAt l<2*L then 2*L-qAt l else qAt l-2*L)≤m ∧
      ∀ i≤max (2*L) (qAt l),texEpochLaneGuideRead D hg (pack.cue.tapeB (Dp+Int.ofNat i)) l.castSucc=decide (i=2*L) ∧
        texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=qAt l) :=by
    have parentMarks (i : Nat) (hi : i≤4*L) : (E (data (pack.reset.tapeB (Dp+Int.ofNat i))) l).2=decide (i=2*L) :=
      congrArg Prod.snd (columns i (Nat.lt_succ_of_le hi) l)
    have written' (i : Nat) (hi : i<4*m+1) : data (pack.cue.tapeB (Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i))=
        data (pack.reset.tapeB (Bc+Int.ofNat e+Int.ofNat i)) :=by
      rw [sameB]
      have bound : i<2*(2*m)+1:=by omega
      exact written i bound
    have raw' (z : Int) (off : ∀ i<4*m+1,z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i) :
        stationarySlotOld gr (pack.cue.tapeB z)=stationarySlotOld gr (pack.reset.tapeB z) :=by
      rw [sameB]
      exact rawExterior z (fun i hi=>by
        have bound : i<2*(2*m)+1:=hi
        exact off i (by omega))
    have enter (i : Nat) (hi : i<4*L+1) : texEpochLaneGuideRead D hg (pack.cue.tapeB (Dp+Int.ofNat i)) l.castSucc=decide (i=2*L) :=by
      rw [sameB]; exact cues i hi l
    exact texActualFirstReturnedLanePhysicalChartsMaterial hp hd hh hr hg D E l source cursor L m e fit Dp Bc read marked
      pack.child pack.reset logical pack.logicalOut pack.childReports pack.virtualExit pack.cue.tapeB
      (fun w=>markedFactor w l) parentMarks written' raw' enter
  have wholeW (z : Int) (lo : W≤z) (hi : z<Bc-2) :
      texEpochRecordLeftRead hg (pack.cue.tapeB z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (pack.cue.tapeB z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (pack.cue.tapeB z)=false :=by
    have cap : z<pack.reset.headB-2:=by rw [pack.resetB]; exact hi
    exact pack.cueGuide z lo cap
  have unique (z : Int) (lo : Dp≤z) (hi : z≤Bc-2) : texEpochMirrorHighMarker D hg (pack.cue.tapeB z)=decide (z=Bc-2) :=by
    by_cases atHigh : z=Bc-2
    · rw [atHigh,sameB]
      exact mirror.trans (decide_eq_true rfl).symm
    · have below : z<Bc-2:=lt_of_le_of_ne hi atHigh
      rw [decide_eq_false atHigh]
      by_cases later : W≤z
      · exact (wholeW z later below).2.2
      · have station : z≤Dp+Int.ofNat (4*L):=by
          change ¬Dp+Int.ofNat (4*L+1)≤z at later
          have w : Int.ofNat (4*L+1)=Int.ofNat (4*L)+Int.ofNat 1:=(Int.ofNat_add_ofNat _ _).symm
          rw [w,←Int.add_assoc] at later
          have typed : ¬(Dp+Int.ofNat (4*L)+1≤z):=later
          omega
        let i:=(z-Dp).toNat
        have cast : (i:Int)=z-Dp:=Int.toNat_of_nonneg (by omega)
        have iCap : i≤4*L:=by
          apply Int.ofNat_le.mp
          change (i:Int)≤Int.ofNat (4*L)
          rw [cast]; omega
        have atI : z=Dp+Int.ofNat i:=by change z=Dp+(i:Int); rw [cast]; omega
        rw [atI,sameB]
        unfold texEpochMirrorHighMarker
        rw [extra i (Nat.lt_succ_of_le iCap),Bool.and_false]
  have gap : W+Int.ofNat (6*m)<Bc-2 :=by
    have h : 6*m+2<(k+10+2)*m :=by
      have eq : 8*m≤(k+10+2)*m:=Nat.mul_le_mul_right m (by omega)
      have kRoom : 9*m≤(k+10+2)*m:=Nat.mul_le_mul_right m (by omega)
      omega
    have cast : Int.ofNat (4*L+1+(k+10+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m):=(Int.ofNat_add_ofNat _ _).symm
    rw [layout,cast,←Int.add_assoc]
    change W+Int.ofNat (6*m)<W+Int.ofNat ((k+10+2)*m)-2
    have hc : (Int.ofNat (6*m+2):Int)<Int.ofNat ((k+10+2)*m):=Int.ofNat_lt.mpr h
    have add : Int.ofNat (6*m+2)=Int.ofNat (6*m)+Int.ofNat 2:=(Int.ofNat_add_ofNat _ _).symm
    rw [add] at hc
    have typed : Int.ofNat (6*m)+(2:Int)<Int.ofNat ((k+10+2)*m):=hc
    omega
  have wHigh (i : Nat) (hi : i≤6*m) : texEpochLaneGuideRead D hg (pack.cue.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) :=by
    have lo : W≤W+Int.ofNat i:=le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have upper :=(Int.add_le_add_left (Int.ofNat_le.mpr hi) W).trans_lt gap
    have actual:=((wholeW _ lo upper).2.1) (Fin.last k)
    have addr : (Fin.last k=Fin.last k ∧ W+Int.ofNat i=W+Int.ofNat (6*m)) ↔ i=6*m :=by
      constructor
      · intro h
        exact Int.ofNat_inj.mp (Int.add_left_cancel h.2)
      · intro h
        subst i
        exact ⟨rfl,rfl⟩
    exact actual.trans (decide_eq_decide.mpr addr)
  have bPose : Bc=B0+Int.ofNat (m+1):=by
    change Dp+Int.ofNat (4*L+1+(k+10+2)*m)=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))+Int.ofNat (m+1)
    have mul : (k+10+2)*m=(k+10+1)*m+m:=by rw [show k+10+2=k+10+1+1 by omega,Nat.add_mul,Nat.one_mul]
    have pos : 0<(k+10+1)*m:=Nat.mul_pos (by omega) mp
    have sum : 4*L+1+(k+10+2)*m=4*L+1+((k+10+1)*m-1)+(m+1):=by omega
    have cast : Int.ofNat (4*L+1+((k+10+1)*m-1)+(m+1))=Int.ofNat (4*L+1+((k+10+1)*m-1))+Int.ofNat (m+1):=(Int.ofNat_add_ofNat _ _).symm
    rw [sum,cast,←Int.add_assoc]
  have bShort (i : Nat) (hi : i<m) :
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (pack.reset.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (pack.reset.tapeB (B0+Int.ofNat i)))=decide (i+1=m) :=by
    have below : B0+Int.ofNat i<Bc-1:=by
      rw [bPose]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add]
      omega
    unfold texActualFirstReflectShortBReadMaterial
    have sameRaw : stationarySlotOld gr (pack.reset.tapeB (B0+Int.ofNat i))=stationarySlotOld gr (pack.reached.tapeB (B0+Int.ofNat i)):=rawHeld _ below
    rw [sameRaw]
    exact resetShort i hi
  have cueRaw (z : Int) (off : ∀ j<2*(2*m)+1,z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat j) :
      stationarySlotOld gr (pack.cue.tapeB z)=stationarySlotOld gr (pack.reset.tapeB z) :=by
    rw [sameB]; exact rawExterior z off
  have short:=texActualFirstReflectShortBChartMaterial (k:=k+10) hg hb hp hB hd hr Dp B0 Bc L m mp fit layout bPose
    pack.reset.tapeB pack.cue.tapeB pack.cue.tapeB pack.cue.tapeB bShort cueRaw rfl rfl
  exact ⟨realA,realB,fun l=>⟨(allCharts l).1,(allCharts l).2.1⟩,fun l=>(allCharts l).2.2,unique,fun z lo hi=>(wholeW z lo hi).1,wHigh,short.2⟩

end TwoTapes.Physical.Preparation
