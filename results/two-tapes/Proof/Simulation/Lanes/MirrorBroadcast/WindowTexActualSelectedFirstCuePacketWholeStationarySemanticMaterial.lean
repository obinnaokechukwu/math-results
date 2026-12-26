module
public import WindowTexActualSelectedFirstCuePacketInitialBChartsMaterial
public import WindowTexActualFirstCueWholeStationarySemanticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same actual selected first cue packet; select no new witness.
The actual local B copy and exterior are from its literal physical
binding, and the one actual strict child exit supplies the virtual
run and raw returned child chart. -/
theorem texActualSelectedFirstCuePacketWholeStationarySemanticMaterial {q a b p h k g u v : Nat}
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
    let _Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let _gr:=texEpochRecordGuidePos hg
    let column:=texActualSelectedRecordColumnMaterial hp hd hr hg E
    (∀ w j,(read w j,marked w j)=column w j) →
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    ∀ i≤4*L,∀ j,column (pack.cue.tapeB (Dp+Int.ofNat i)) j=
      (pack.logicalOut.data j (texActualFixedRecordCoordinate logical L i j),
        decide (texActualFixedRecordCoordinate logical L i j=pack.logicalOut.head j)) :=by
  subst blocks
  intro L e m Dp Bc gr column factor binding
  let c:=phaseSpliceView (0:Fin 3) pack.reset
  have actual:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk D hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl
    s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  unfold TexActualSelectedFirstCueLocalBindingMaterial at binding
  have sameB:=binding.1
  have written:=actual.2.2.2.2.2.2.1
  have rawExterior:=actual.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have columns:=pack.inputCue.2.2.2.2.2.2.2.1
  have fit : m≤L:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le s (texShortScale s))
  obtain ⟨reports,virtual,_,_,exitChart⟩:=pack.virtualExit
  have parent (i:Nat)(hi:i≤4*L)(j:Fin k):column (pack.reset.tapeB (Dp+Int.ofNat i)) j=
      (logical.data j (texActualFixedRecordCoordinate logical L i j),decide (i=2*L)):=columns i (Nat.lt_succ_of_le hi) j
  have child (i:Nat)(hi:i≤4*m)(j:Fin k):column (pack.reset.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
      (pack.logicalOut.data j (texActualFixedRecordCoordinate logical m i j),
        decide (texActualFixedRecordCoordinate logical m i j=pack.logicalOut.head j)):=by
    have f:=exitChart ⟨i,Nat.lt_succ_of_le hi⟩ j
    have both: (read (pack.reset.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j,
        marked (pack.reset.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j)=
      (pack.logicalOut.data j (texActualFixedRecordCoordinate logical m i j),
        decide (texActualFixedRecordCoordinate logical m i j=pack.logicalOut.head j)):=Prod.ext f.1 f.2
    exact (factor _ j).symm.trans both
  have put (i:Nat)(hi:i≤4*m)(j:Fin k):column (pack.cue.tapeB (Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i)) j=
      column (pack.reset.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j:=by
    rw [sameB]
    have bound:i<2*(2*m)+1:=by omega
    have measured:=written i bound
    exact congrArg (fun d:Fin p=>E d j) measured
  have off (z:Int)(outside:∀ i≤4*m,z≠Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat i)(j:Fin k):
      column (pack.cue.tapeB z) j=column (pack.reset.tapeB z) j:=by
    rw [sameB]
    have held:=rawExterior z (fun i hi=>by
      have bound:i<2*(2*m)+1:=hi
      exact outside i (by omega))
    unfold column texActualSelectedRecordColumnMaterial
    rw [held]
    rfl
  exact texActualFirstCueWholeStationarySemanticMaterial source L m cursor fit logical pack.logicalOut reports virtual column
    pack.reset.tapeB pack.cue.tapeB Dp (Bc+Int.ofNat e) parent child put off

end TwoTapes.Physical.Preparation
