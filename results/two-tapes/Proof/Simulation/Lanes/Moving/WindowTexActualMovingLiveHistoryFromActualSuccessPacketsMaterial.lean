module
public import WindowTexActualMovingLiveHistoryAfterMeasuredSuccessMaterial
public import WindowTexActualMovingShiftedPhysicalPacketCompactMaterial
public import WindowTexActualMovingSuccessContinuationPacketCompactMaterial
public import WindowTexActualMovingLiveHeadIndexMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual common return, successful measured shift, success49,
and next decision20 produce the complete next live history. All
physical facts below are exactly those of these named attained
packets, and the one child supplies its actual logical trace. -/
theorem texActualMovingLiveHistoryFromActualSuccessPacketsMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃(Fin k → Fin g×Bool)) (filler:Fin g)
    (mode shiftMode nextMode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e n:Nat)
    (parent logical logicalOut:TexActualVirtualRecordMaterial k g) (origin:Fin k → Int)
    (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
    (referenceA:Int → Fin (2*TexSelectedAllocatorFullA p a))
    (referenceB:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (x returned:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (prior:TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      mode A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail referenceA referenceB x)
    (more:1+(n+1)<2^u)(mp:0<m)(Kp:8≤K)(layout:W=D0+Int.ofNat (4*L+1))
    (layoutB:Bc=W+Int.ofNat ((k+10+2)*m)) (bpLt:Bp<W)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat)(rows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source m cursor logical=some (logicalOut,rows))
    (fit:∀l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤logical.head l∧logical.head l≤center l+Int.ofNat m)
    (nextFit:∀l,let center:=texActualMovingCenterAtMaterial origin reverse used (n+1)
      center l-Int.ofNat m≤logicalOut.head l∧logicalOut.head l≤center l+Int.ofNat m) :
    let j:=1+n
    let Aj:=A1+Int.ofNat (j*(K*m))
    let AjNext:=A1+Int.ofNat ((j+1)*(K*m))
    let center:=texActualMovingCenterAtMaterial origin reverse used n
    (∀z,z<Aj∨Aj+Int.ofNat (K*m)≤z → returned.tapeA z=x.tapeA z) → (∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (returned.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z)))) → (∀z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (returned.tapeA z)=decide (z=A1)) → (∀z,z<W → returned.tapeB z=x.tapeB z) → (∀i<m,let w:=texActualDetectorFixedShortRead hp ha hA (returned.tapeA (Aj+Int.ofNat i));rulerHighBit w=decide (i+1=m)) → (let Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀i<e,let w:=returned.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e))∧
      (e=0 → Hdr.token (returned.tapeB Bc)=false)) → ∀ shift:TexActualMovingShiftedPhysicalPacketCompactMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E
      shiftMode Aj W Bc B0 ALo Bp m u e j K center reverse used logicalOut returned,
    (∀z,z<Aj∨Aj+Int.ofNat (K*m)≤z → shift.out.tapeA z=returned.tapeA z) → (∀z,z<W → shift.out.tapeB z=returned.tapeB z) → ∀ next:TexActualMovingSuccessContinuationPacketCompactMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E
      nextMode Aj AjNext W Bc B0 ALo m u j K shift.out,
    (∀z,(∀i≤4*m,z≠AjNext+Int.ofNat i) → stationarySlotOld (by decide:0<2) (next.out.tapeA z)=stationarySlotOld (by decide:0<2) (shift.out.tapeA z)) → TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      nextMode A1 Bp D0 W Bc B0 ALo K L m u e (n+1) parent logicalOut origin reverse used trail referenceA referenceB next.out :=by
  intro j Aj AjNext center retOff retLow retHome retB retShort retHeader shift shiftOff shiftB next oldA
  have nextCenter:texActualSignedShiftedCenterMaterial center reverse used=texActualMovingCenterAtMaterial origin reverse used (n+1):=
    texActualMovingCenterAtSuccMaterial origin reverse used n
  have usedCap:∀l,used l≤m:=by
    obtain ⟨h,fields⟩:=prior.inlet
    exact fields.usedBound
  have span:AjNext=Aj+Int.ofNat (K*m):=by
    dsimp only [AjNext,Aj,j]
    rw [Nat.add_mul,Nat.one_mul,show Int.ofNat ((1+n)*(K*m)+K*m)=Int.ofNat ((1+n)*(K*m))+Int.ofNat (K*m) from (Int.ofNat_add_ofNat _ _).symm,Int.add_assoc]
  have cap4:4*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  have widthPos:0<K*m:=Nat.mul_pos (by omega) mp
  have bigRoom:12*m≤(k+10+2)*m:=Nat.mul_le_mul_right _ (by omega)
  have int6:0<Int.ofNat (6*m):=Int.ofNat_lt.mpr (Nat.mul_pos (by decide) mp)
  have mK:m≤K*m:=by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (show 1≤K by omega)
  have outerOff(z:Int)(hz:z<Aj∨AjNext+Int.ofNat (K*m)≤z):next.out.tapeA z=x.tapeA z:=by
    have pos:Int.ofNat (K*m)>0:=Int.ofNat_lt.mpr widthPos
    have neq:z≠Aj:=by omega
    have dis(i:Nat)(hi:i≤4*m):z≠AjNext+Int.ofNat i:=by
      have ii:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr (hi.trans_lt cap4)
      have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have outer:z<Aj∨Aj+Int.ofNat (K*m)≤z:=by omega
    exact (next.aOff z neq dis).trans ((shiftOff z outer).trans (retOff z outer))
  have futureDatum(d:Nat)(_hd:j+1+d+1<2^u)(l:Fin k)(i:Nat)(hi:i<m):
      texEpochIncomingSlotDatum hp E (next.out.tapeA (A1+Int.ofNat ((j+1+d)*(K*m))+Int.ofNat i)) l=
      texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((j+1+d)*(K*m))+Int.ofNat i)) l:=by
    let cell:=A1+Int.ofNat ((j+1+d)*(K*m))+Int.ofNat i
    have delta:(j+1)*(K*m)≤(j+1+d)*(K*m):=Nat.mul_le_mul_right _ (by omega)
    have cast:Int.ofNat (j*(K*m)+K*m)=Int.ofNat (j*(K*m))+Int.ofNat (K*m):=(Int.ofNat_add_ofNat _ _).symm
    rw [Nat.add_mul,Nat.one_mul] at delta
    have cmp:Int.ofNat (j*(K*m)+K*m)≤Int.ofNat ((j+1+d)*(K*m)):=Int.ofNat_le.mpr delta
    rw [cast] at cmp
    have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have bound:Aj+Int.ofNat (K*m)≤cell:=by dsimp only [Aj,cell]; omega
    change texEpochIncomingSlotDatum hp E (next.out.tapeA cell) l=texEpochIncomingSlotDatum hp E (x.tapeA cell) l
    rw [next.datum,shiftOff cell (.inr bound),retOff cell (.inr bound)]
  have future:=texActualMovingFutureIncomingAfterMeasuredSuccessMaterial hp E A1 K m (2^u) j center reverse used filler logical logicalOut
    source cursor rows actual fit x.tapeA next.out.tapeA prior.future futureDatum
  have navEq(z:Int):texActualMovingStageNavReadMaterial hN hw ha hA hp (next.out.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (returned.tapeA z):=
    (next.nav z).trans (shift.nav z)
  have lowEq(z:Int):rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (next.out.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z))):=by
    rw [navEq]; exact retLow z
  have homeEq(z:Int)(lo:A1≤z)(hi:z<A1+Int.ofNat (K*L)):
      texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (next.out.tapeA z)=decide (z=A1):=by
    unfold texActualRetainedOriginReadMaterial
    rw [navEq]; exact retHome z lo hi
  have beforeW(z:Int)(hz:z<W):next.out.tapeB z=x.tapeB z:=(next.bOff z (.inl hz)).trans ((shiftB z hz).trans (retB z hz))
  have headNext:=texActualMovingLiveHeadIndexMaterial (texActualMovingCenterAtMaterial origin reverse used (n+1)) logicalOut.head reverse m nextFit
  obtain ⟨head,headBound,headValue⟩:=headNext
  have navLow(i:Nat)(hi:i≤4*m):
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (next.out.tapeA (AjNext+Int.ofNat i))))=decide (i=0):=by
    have r:=prior.referenceLow (j+1) more i (hi.trans_lt cap4)
    have addr:A1+Int.ofNat ((j+1)*(K*m)+i)=AjNext+Int.ofNat i:=by
      dsimp only [AjNext]
      rw [show Int.ofNat ((j+1)*(K*m)+i)=Int.ofNat ((j+1)*(K*m))+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm,Int.add_assoc]
    rw [addr] at r
    rw [lowEq]; exact r
  have savedClean(i:Nat)(hi:i≤m+1):
      texEpochRecordLeftRead hg (next.out.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=false:=by
    let z:=W+Int.ofNat (6*m)+Int.ofNat i
    have sum:Int.ofNat (6*m+i)=Int.ofNat (6*m)+Int.ofNat i:=(Int.ofNat_add_ofNat _ _).symm
    have lo:W<z:=(Int.lt_add_of_pos_right W int6).trans_le
      (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i)))
    have upper:z≤Bc-2:=by
      have room:6*m+i+2≤(k+10+2)*m:=(show 6*m+i+2≤12*m by omega).trans bigRoom
      have r:Int.ofNat (6*m+i+2)≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr room
      rw [show Int.ofNat (6*m+i+2)=Int.ofNat (6*m+i)+2 from (Int.ofNat_add_ofNat _ _).symm,sum] at r
      dsimp only [z]
      rw [layoutB]
      omega
    exact (next.left z lo.le upper).trans (decide_eq_false (ne_of_gt lo))
  have header:let Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀i<e,let w:=next.out.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e))∧
      (e=0 → Hdr.token (next.out.tapeB Bc)=false):=by
    refine ⟨?_,?_⟩
    · intro i hi
      have lower:Bc≤Bc+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      rw [next.bOff _ (.inr lower),shift.header _ lower]
      exact retHeader.1 i hi
    · intro h
      rw [next.bOff Bc (.inr le_rfl),shift.header Bc le_rfl]
      exact retHeader.2 h
  have window(l:Fin k)(i:Nat)(hi:i≤6*m):let z:=texActualOrientedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used (n+1) l) m (reverse l) i
    texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (next.out.tapeB (W+Int.ofNat i))) l=
      (logicalOut.data l z,decide (z=logicalOut.head l)):=by
    rw [next.windowRaw l i hi,←nextCenter]
    exact shift.window l i hi
  have rightFull(z:Int)(lo:W≤z)(hi:z≤Bc-1):
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (next.out.tapeB z)=(1:Fin 2))=decide (z=Bc-1):=by
    rw [next.guide]
    by_cases h:W+Int.ofNat (6*m)≤z
    · exact shift.right z h hi
    · have upper:z≤Bc-2:=by
        rw [layoutB]
        have r:Int.ofNat (6*m+2)≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr ((show 6*m+2≤12*m by omega).trans bigRoom)
        rw [show Int.ofNat (6*m+2)=Int.ofNat (6*m)+2 from (Int.ofNat_add_ofNat _ _).symm] at r
        omega
      rw [shift.rawHome z (bpLt.le.trans lo) upper,decide_eq_false (by omega:z≠Bp),decide_eq_false (by omega:z≠Bc-1)]
  have futureNew:TexActualMovingFutureIncomingMaterial hp E A1 K m (2^u) (1+(n+1))
      (texActualMovingCenterAtMaterial origin reverse used (n+1)) reverse used filler logicalOut next.out.tapeA:=by
    rw [←nextCenter]
    exact future
  have inlet:TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D E nextMode (decide (1+(n+1)+1<2^u))
      AjNext W Bc B0 ALo m u e (j+1) logicalOut head used (texActualMovingCenterAtMaterial origin reverse used (n+1)) reverse next.out:=by
    refine ⟨next.state,next.poseA,next.poseB,usedCap,headBound,headValue,?_,window,?_,next.short,navLow,next.cap,?_,?_,?_,?_,rightFull,header,(fun _=>savedClean),next.shortB,next.arith,next.count⟩
    · intro ordinary l i hi
      have date:1+(n+1)+0+1<2^u:=by have h:=of_decide_eq_true ordinary; omega
      have h:=futureNew 0 date l i hi
      have addr:A1+Int.ofNat ((1+(n+1)+0)*(K*m))=AjNext:=by
        dsimp only [AjNext,j]
        rfl
      rw [addr] at h
      by_cases active:i<used l
      · rw [ite_eq_left active] at h
        exact (congrArg Prod.snd h).trans (decide_eq_true active).symm
      · rw [ite_eq_right active] at h
        exact (congrArg Prod.snd h).trans (decide_eq_false active).symm
    · intro l; exact (next.signs l).trans (shift.signs l)
    · intro i hi
      have r:Int.ofNat (i+2)≤Int.ofNat ((k+10+2)*m):=
        Int.ofNat_le.mpr ((show i+2≤12*m by omega).trans bigRoom)
      rw [show Int.ofNat (i+2)=Int.ofNat i+2 from (Int.ofNat_add_ofNat _ _).symm] at r
      have top:W+Int.ofNat i≤Bc-2:=by rw [layoutB]; omega
      have eq:(W+Int.ofNat i=W)↔i=0:=by
        simp only [Int.ofNat_eq_natCast]
        omega
      exact (next.left _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) top).trans
        (decide_eq_decide.mpr eq)
    · intro i hi
      have eq:(W+Int.ofNat i=W+Int.ofNat (6*m))↔i=6*m:=by
        simp only [Int.ofNat_eq_natCast]
        omega
      exact (next.wall _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) (Int.add_le_add_left (Int.ofNat_le.mpr (show i≤8*m by omega)) _)).trans
        (decide_eq_decide.mpr eq)
    · intro z lo hi
      exact next.wall z ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans lo) hi
    · intro l z lo hi; exact next.zero l z lo.le hi
  have retiredFlag:texEpochSlotOneWindowCap (next.out.tapeA Aj)=false:=by
    unfold texEpochSlotOneWindowCap
    rw [next.capRetired]
    rfl
  have retiredShort(i:Nat)(hi:i<m):
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA (next.out.tapeA (Aj+Int.ofNat i)))=decide (i+1=m):=by
    have dis(t:Nat)(_ht:t≤4*m):Aj+Int.ofNat i≠AjNext+Int.ofNat t:=by
      have upper:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr (hi.trans_le mK)
      have nn:0≤Int.ofNat t:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have held:=oldA _ dis
    have shortEq:texActualDetectorFixedShortRead hp ha hA (next.out.tapeA (Aj+Int.ofNat i))=
        texActualDetectorFixedShortRead hp ha hA (shift.out.tapeA (Aj+Int.ofNat i)):=by unfold texActualDetectorFixedShortRead; rw [held]
    rw [shortEq,shift.shortA i hi]
    exact retShort i hi
  exact texActualMovingLiveHistoryAfterMeasuredSuccessMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode nextMode
    A1 Bp D0 W Bc B0 ALo K L m u e n parent logical logicalOut origin reverse used trail referenceA referenceB x next.out
    prior more mp Kp layout source cursor rows actual fit ⟨head,inlet⟩
    (fun l i hi=>(next.datum _ l).trans (shift.emitted l i hi))
    (fun l i hi=> (congrArg Prod.snd (next.datum _ l)).trans (shift.valid l i hi))
    futureDatum outerOff lowEq homeEq retiredFlag retiredShort beforeW next.left
    (fun z lo hi=>(next.guide z).trans (shift.rawHome z lo hi)) next.zero

end TwoTapes.Physical.Preparation
