module
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualSelectedFirstOrderMeasuredMaterial
public import WindowTexActualFirstReturnCue79ParentLeasesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual first comparator measurement on the exact attained
enlarged cue79 tapes/heads. The true same already chosen child
virtual exit, measured cue transfer and original parent rectangle
supply the actual marked coordinate, lane cue, short ruler
and read/write grants. No independently elected local seed. -/
theorem texActualSelectedEnlargedCue79FirstOrderMeasuredMaterial {Q a b p h k g K : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (child before : Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (s blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (Bp : Int)
    (logical logicalOut : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (reports : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ownsA ownsB writesA writesB : Int→Prop) :
    let c:=phaseSpliceView (0:Fin 3) before
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bp+Int.ofNat s
    let lane : Fin k:=⟨0,hk⟩
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
    (∀ w,marked w lane=returned w) →
    TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child before logical logicalOut reports →
    TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr E c s blocks Bp logical reached ownsA ownsB writesA writesB →
    let cueTable:=texActualFirstReturnSelectedCue79TableMaterial hk G hg hp h0 hc hb hB hN hw ha hA hd hh hr E
    let cueSeed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let cuePaid:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    let cueOut:=run cueTable cueSeed cuePaid
    let orderSeed:=phaseSpliceView (0:Fin 13) cueOut
    let p0:=2*L
    let q0:=(Int.ofNat p0+logicalOut.head lane-logical.head lane).toNat
    let used:=if q0<p0 then p0-q0 else q0-p0
    let T:=texActualSelectedFirstOrderTableMaterial hk G hg hp ha hA hd hh hr E
    let pre:=max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)
    let paid:=pre+m
    let R:=run T orderSeed
    let out:=R paid
    q0≤4*L ∧ used≤m ∧
    (∀ t<paid,(R t).state≠8 ∧ (R t).state≠10 ∧ (R t).state≠12) ∧
    out.state=(if p0=q0 then (8:Fin 13) else if p0<q0 then 10 else 12) ∧ paid≤8*L ∧
    out.headA=orderSeed.headA+Int.ofNat (m-1) ∧ out.headB=Dp+Int.ofNat q0 ∧
    (∀ i<m,F.pref (out.tapeA (orderSeed.headA+Int.ofNat i))=decide (i<used) ∧ F.cap (out.tapeA (orderSeed.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t,∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp ((R t).tapeA z)=
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (orderSeed.tapeA z)) ∧
    (∀ t,(R t).tapeB=orderSeed.tapeB) ∧
    (∀ j≠lane,∀ t z,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E ((R t).tapeA z) j=
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (orderSeed.tapeA z) j) ∧
    (∀ t z,(texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E ((R t).tapeA z) lane).1=
      (texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (orderSeed.tapeA z) lane).1) ∧
    (∀ z,out.tapeA z≠orderSeed.tapeA z → writesA z) :=by
  intro c L e m Bc Dp lane gr data returned F markedFactor exit input
    cueTable cueSeed n Dleft Dhigh capPaid stagePaid destPaid homePaid cuePaid cueOut orderSeed p0 q0 used T pre paid R out
  have cueFields:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk G hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl s blocks positive Kroom Bp logical reached ownsA ownsB writesA writesB input
  obtain ⟨_pose,_childHeader,_zeroToken,_childRecord,_nav,_guide,_header,columns,_ends,_short,_rawHeld,aRect,bRect⟩:=input
  obtain ⟨_measured,_cost,_cueMode,_early,cueA,cueB,written,cues,_extra,_mirror,cap,_protected,_left,_writesB,_exterior,_heldA,_payload,_writesA,rawExterior⟩:=cueFields
  obtain ⟨mp,fit,_eBound,_sBound,_bPose,_bSpan,_stationRoom,slotGrant,_approach,_shortB,_caller,_headLease,_recordLease,_corridorA,_corridorB,stationGrant,_tuple,_mirrorGrant⟩:=
    texActualFirstReturnCue79ParentLeasesMaterial s blocks K positive Kroom c.headA Bp ownsA ownsB writesA writesB aRect bRect
  have parentMarks (i : Nat) (hi : i≤4*L) : returned (before.tapeB (Dp+Int.ofNat i))=decide (i=2*L) :=by
    have f:=congrArg Prod.snd (columns i (Nat.lt_succ_of_le hi) lane)
    exact f
  have written' (i : Nat) (hi : i<4*m+1) : data (orderSeed.tapeB (Dleft+Int.ofNat i))=
      data (before.tapeB (Bc+Int.ofNat e+Int.ofNat i)) :=by
    have h : i<n :=by dsimp [n]; omega
    exact written i h
  have exterior' (z : Int) (off : ∀ i<4*m+1,z≠Dleft+Int.ofNat i) :
      stationarySlotOld gr (orderSeed.tapeB z)=stationarySlotOld gr (before.tapeB z) :=by
    apply rawExterior z
    intro i hi
    have bound : i<2*(2*m)+1 :=hi
    exact off i (by omega)
  have cap' (i : Nat) (hi : i<m) : F.cap (orderSeed.tapeA (orderSeed.headA+Int.ofNat i))=decide (i+1=m) :=by
    have head : orderSeed.headA=c.headA :=cueA
    rw [head]
    exact (cap i hi).2
  have slot (i : Nat) (hi : i≤4*m) : ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i) :=
    slotGrant i hi
  have ownA (i : Nat) (hi : i<m) : ownsA (orderSeed.headA+Int.ofNat i) :=by
    have head : orderSeed.headA=c.headA :=cueA
    rw [head]
    exact (slot i (by omega)).1
  have writeA (i : Nat) (hi : i<m) : writesA (orderSeed.headA+Int.ofNat i) :=by
    have head : orderSeed.headA=c.headA :=cueA
    rw [head]
    exact (slot i (by omega)).2
  have ownB (i : Nat) (hi : i≤4*L) : ownsB (Dp+Int.ofNat i) := (stationGrant i hi).1
  have entered (i : Nat) (hi : i<4*L+1) : texEpochLaneGuideRead G hg (orderSeed.tapeB (Dp+Int.ofNat i)) lane.castSucc=decide (i=2*L) :=
    cues i hi lane
  have poseB : orderSeed.headB=Dp :=cueB
  have chart:=texActualFirstReturnedLanePhysicalChartsMaterial hp hd hh hr hg G E lane source cursor L m e fit Dp Bc read marked
    child before logical logicalOut reports exit orderSeed.tapeB markedFactor parentMarks written' exterior' entered
  have actual:=texActualSelectedFirstOrderMeasuredMaterial hk G hg hp ha hA hd hh hr E source cursor L m e mp fit Dp Bc read marked
    child before logical logicalOut reports exit orderSeed rfl poseB ownsA ownsB writesA
    markedFactor parentMarks written' exterior' entered cap' ownA ownB writeA
  exact ⟨chart.1,chart.2.1,actual⟩

end TwoTapes.Physical.Preparation
