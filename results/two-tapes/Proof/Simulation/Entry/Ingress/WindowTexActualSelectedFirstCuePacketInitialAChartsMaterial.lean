module
public import WindowTexActualSelectedFirstCueParentPacketMaterial
public import WindowTexActualEnlargedFirstBroadcastSentinelChartMaterial
public import WindowTexActualFirstBroadcastNavChartsMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual attained cue-only initial A chart, using the exact same native startup/reset/cue field proof, no subsequent physical lane assumed. -/
theorem texActualSelectedFirstCuePacketInitialAChartsMaterial {q a b p h k g u v : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (D : (Fin (k+1)→Bool)≃Fin h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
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
    let _L:=2^s
    let m:=2^texShortExponent s
    let scale:=texShortScale s
    let N:=2^scale-2
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (pack.cue.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (pack.cue.tapeA (A1+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (pack.cue.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (pack.cue.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (pack.cue.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=
      (if j=N then (1:Fin 2) else 0)) :=by
  intro L m scale N
  have mp : 0<m:=Nat.two_pow_pos _
  have Kp : 0<K:=(by decide : 0<8).trans_le Kroom
  have up : 0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have p2 : 2≤2^scale:=by
    have h:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤scale from up)
    simpa only [Nat.pow_one] using h
  have slots : N+2=2^scale:=by dsimp [N]; omega
  have total : (N+2)*(K*m)=K*L:=by
    rw [slots,show L=2^scale*m from (texLiteralAllocatorWidthTimesSlots s).1.symm]
    ac_rfl
  have producerPose : pack.producer.headA=A1+Int.ofNat ((N+2)*(K*m)-1):=by rw [total]; exact pack.producerPose
  have flag : ∀ i<(N+2)*(K*m),stationarySlotPayload (by decide : 0<2)
      (pack.reached.tapeA (pack.producer.headA-Int.ofNat i))=if i=K*m-1 then (1:Fin 2) else 0:=by
    rw [total]; exact pack.startupFlag
  have startupHigh : ∀ j<N+2,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (pack.reached.tapeA (A1+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m):=by rw [slots]; exact pack.startupHigh
  have startupOrigin : ∀ i<(N+2)*(K*m),texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp
      (pack.reached.tapeA (A1+Int.ofNat i))=decide (i=0):=by rw [total]; exact pack.startupOrigin
  have initial:=texActualEnlargedFirstBroadcastSentinelChartMaterial hN hw ha hA hp A1 pack.producer.headA K m
    (N+2) N mp Kroom rfl pack.reached.tapeA pack.reset.tapeA pack.cue.tapeA pack.cue.tapeA pack.cue.tapeA pack.cue.tapeA
    producerPose flag (fun z hi=>pack.resetExteriorA z (Or.inr hi)) pack.cueFlag pack.cueNav (fun _=>rfl) rfl (fun _ _=>rfl)
  have nav:=texActualFirstBroadcastNavChartsMaterial ha0 hN hw ha hA hp A1 (K*m) N (Nat.mul_pos Kp mp)
    pack.reached.tapeA pack.reset.tapeA pack.cue.tapeA pack.cue.tapeA startupHigh startupOrigin pack.resetChart
    pack.cueNav (fun _=>rfl) initial.2
  exact ⟨pack.cueShort,nav.2.1,nav.2.2,nav.1,initial.1⟩

end TwoTapes.Physical.Preparation
