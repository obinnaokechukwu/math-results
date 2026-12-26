module
public import WindowTexActualRootSelectedPositiveFreshPrefixMaterial
public import WindowTexActualRootOriginScratchStaticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Distinct positive opening prefix with its own genuinely
fresh absolute-origin scratch marker. The old 54-mode fresh
prefix is preserved unchanged; this actual append adds 38
fixed states and 14N+2 paid ticks. -/
def texActualRootSelectedOriginMarkedFreshPrefixTableMaterial {perm guides base p h k : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) :
    Table 92 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let U:=texActualRootSelectedPositiveFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let V:=texActualRootOriginScratchPrepareTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) low high
  phaseSpliceTable U V 53 0

theorem texActualRootSelectedOriginMarkedFreshPrefixMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootSelectedOriginMarkedFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
    let c0:=phaseSpliceOldCfg 40 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 c))
    let seed:=phaseSpliceOldCfg 38 c0
    let paid:=(N+N)+(11*N+2)+(4*N+(6*N+1)+6*N)+((6*N+1)+4*N+(1+4*N))
    let out:=run T seed paid
    let gr:=texEpochRecordGuidePos hg
    TexEpochMeasuredBankCut T seed paid 91 ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=false) ∧
    (∀ z,stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ i≤4*N,texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      stationarySlotPayload (by decide : 0<2) (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧
    paid=43*N+5 :=by
  intro T c0 seed paid out gr
  let U:=texActualRootSelectedPositiveFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let V:=texActualRootOriginScratchPrepareTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) low high
  obtain ⟨first,xA,xB,xPerm,xGuide,xRaw,xBGuide,xMaster,firstBill⟩:=
    texActualRootSelectedPositiveFreshPrefixMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D c N positive entry origin chart
      ownsA ownsB writesA writesB grantA grantB
  let p0:=(N+N)+(11*N+2)+(4*N+(6*N+1)+6*N)
  let x:=run U c0 p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=(-3:Int)*Int.ofNat N:=xA
  have dB : d.headB=c.headB:=xB
  have dChart (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB]
    exact xMaster i hi
  obtain ⟨second,yA,yB,yHeldB,yRaw,yOrigin,secondBill⟩:=
    texActualRootOriginScratchNamedMaterial low high d N positive rfl dA dChart
      ownsA ownsB writesA grantA (fun i hi=>by rw [dB]; exact (grantB i (by omega)).1)
  let q0:=(6*N+1)+4*N+(1+4*N)
  have secondCut : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 38) x) q0 37 ownsA ownsB:=second
  have qBill : q0=14*N+2:=secondBill
  have qpos : 0<q0:=by rw [qBill]; exact Nat.succ_pos _
  obtain ⟨cut,endEq⟩:=texEpochMeasuredBankAppend U V c0 p0 q0 53 0 37 ownsA ownsB first secondCut qpos
  let y:=run V (phaseSpliceView (0:Fin 38) x) q0
  have final : out=phaseSpliceNewCfg 54 y:=endEq
  have outA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have outB : out.tapeB=d.tapeB:=(congrArg (fun q=>q.tapeB) final).trans yHeldB
  have deep (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (out.tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (d.tapeA z):=by
    rw [outA]
    unfold texActualRootSelectedDeepAReadMaterial
    rw [show stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (d.tapeA z) from yRaw z]
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact (congrArg (texActualEpochPermanentReadMaterial EP) (deep z)).trans (xPerm z)
  · intro z lo hi j
    have eq:=congrArg (texActualEpochGuideReadMaterial EG) (deep z)
    exact (congrFun eq j).trans (xGuide z lo hi j)
  · intro z
    rw [outB]
    exact xRaw z
  · intro i hi
    rw [outB]
    exact xBGuide i hi
  · intro i hi
    rw [outB]
    exact xMaster i hi
  · intro z lo hi
    rw [outA]
    exact yOrigin z lo hi
  · change p0+q0=43*N+5
    have pBill : p0=29*N+3:=firstBill
    rw [pBill,qBill]
    omega

end TwoTapes.Physical.Preparation
