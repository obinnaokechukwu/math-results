module
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualLateMovingFullHeaderWriterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The genuine first smaller child's header is still physically installed in
the sibling strip at the actual chosen all-lane/final10 endpoint. It is
transported through the measured cue exterior and the measured native full-lane
raw exterior; no header value is inferred from a mode. -/
theorem texActualFirstMovingHeaderFromMountedCueMaterial {q a b p h k g u v:Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q) (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (binding : TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E pack.reset pack.cue s (k+10) Bp)
    (cost:Fin k→Nat)
    (receipt : TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft
      returned cueMode readyMode ownsA ownsB writesA writesB pack cost) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let ready:=run S pack.cue paid
    let gr:=texEpochRecordGuidePos hg
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    (∀ i<e,let w:=ready.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
    (e=0→H.token (ready.tapeB Bc)=false) :=by
  intro L e m Dp Bc paid ready gr H
  let c:=phaseSpliceView (0:Fin 3) pack.reset
  have localRun:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk D hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl
    s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  unfold TexActualSelectedFirstCueLocalBindingMaterial at binding
  have sameB:=binding.1
  have rawExterior:=localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have fit:m≤L:=Nat.pow_le_pow_right (by decide:0<2) (Nat.sub_le s (texShortScale s))
  have cueHeld (z:Int)(hz:Bc≤z):stationarySlotOld gr (pack.cue.tapeB z)=stationarySlotOld gr (pack.reset.tapeB z):=by
    have outside (i:Nat)(hi:i<2*(2*m)+1):z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i:=by
      have mZ:Int.ofNat m≤Int.ofNat L:=Int.ofNat_le.mpr fit
      have iZ:Int.ofNat i≤Int.ofNat (4*m):=Int.ofNat_le.mpr (by omega)
      have below:Bc>Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i:=by
        dsimp only [Bc]
        have nonneg:Int.ofNat 0≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr (Nat.zero_le _)
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at mZ iZ nonneg ⊢
        omega
      exact ne_of_gt (below.trans_le hz)
    rw [sameB]
    exact rawExterior z outside
  unfold TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial at receipt
  have allHeld (z:Int)(hz:Bc≤z):ready.tapeB z=pack.cue.tapeB z:=by
    have finalEcho:=receipt.2.2.2.2.2.2.2.1
    have measuredEcho:=receipt.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [measuredEcho,finalEcho]
    have beyond:Bc-2<z:=by omega
    exact receipt.2.2.2.2.1.2.2.2 z beyond
  have rawHeld (z:Int)(hz:Bc≤z):stationarySlotOld gr (ready.tapeB z)=stationarySlotOld gr (pack.reset.tapeB z):=by
    rw [allHeld z hz]
    exact cueHeld z hz
  refine ⟨?_,?_⟩
  · intro i hi
    have hz:Bc≤Bc+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have held:=rawHeld (Bc+Int.ofNat i) hz
    have digits:=pack.inputCue.2.1 i hi
    change (H.token (pack.reset.tapeB (Bc+Int.ofNat i))=true ∧ H.first (pack.reset.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧
      H.last (pack.reset.tapeB (Bc+Int.ofNat i))=decide (i+1=e)) at digits
    have t:=congrArg (fun x=>(texChildHeaderPackedWriter hd).token (unitRulerOld hr x)) held
    have f:=congrArg (fun x=>(texChildHeaderPackedWriter hd).first (unitRulerOld hr x)) held
    have l:=congrArg (fun x=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr x)) held
    exact ⟨t.trans digits.1,f.trans digits.2.1,l.trans digits.2.2⟩
  · intro ez
    have held:=rawHeld Bc le_rfl
    have digit:=pack.inputCue.2.2.1 ez
    change H.token (pack.reset.tapeB Bc)=false at digit
    have t:=congrArg (fun x=>(texChildHeaderPackedWriter hd).token (unitRulerOld hr x)) held
    exact t.trans digit

end TwoTapes.Physical.Preparation
