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

/-- Actual selected cue raw Bp guide chart on the right-hand moving
corridor. Every interior bit is carried from real reset input
through the exact measured cue observer and same-tape binding;
the right endpoint's physical bit is separately proved by the
actual caller-cell write/return custody, not inferred from code. -/
theorem texActualSelectedFirstCuePacketRawRightChartMaterial {q a b p h k g u v : Nat}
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
    let m:=2^texShortExponent s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → bp (pack.cue.tapeB z)=decide (z=Bc-1) :=by
  subst blocks
  intro L m Dp W Bc bp binding exactRight
  let c:=phaseSpliceView (0:Fin 3) pack.reset
  have actual:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk D hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl
    s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  unfold TexActualSelectedFirstCueLocalBindingMaterial at binding
  obtain ⟨sameB,_,_,_⟩:=binding
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,heldB,_,_,_,_,_,_,_⟩:=actual
  obtain ⟨_,_,_,_,_,resetGuide,_,_,_,_,_,_,_⟩:=pack.inputCue
  intro z lo hi
  by_cases here : z=Bc-1
  · rw [here]
    change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=(1:Fin 2))=decide (Bc-1=Bc-1)
    rw [exactRight]
    exact (decide_eq_true rfl).trans (decide_eq_true rfl).symm
  · have below : z≤Bc-2:=by omega
    have left : Bp<z:=by
      have s0 : (0:Int)≤Int.ofNat s:=Int.ofNat_le.mpr (Nat.zero_le _)
      have L0 : (0:Int)<Int.ofNat (4*L+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ (4*L))
      have m0 : (0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
      change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z at lo
      omega
    have held : bp (pack.cue.tapeB z)=bp (pack.reset.tapeB z):=by
      rw [sameB]
      exact (heldB z).2.2
    have falseAt : bp (pack.reset.tapeB z)=decide (z=Bp):=resetGuide z left.le below
    rw [held,falseAt,decide_eq_false (ne_of_gt left),decide_eq_false here]

end TwoTapes.Physical.Preparation
