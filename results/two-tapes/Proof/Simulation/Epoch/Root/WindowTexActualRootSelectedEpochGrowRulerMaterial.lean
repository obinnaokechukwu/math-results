module
public import WindowTexActualRootMasterToScratchCodecMaterial
public import WindowTexActualRootScratchToMasterCodecMaterial
public import WindowTexActualRootEpochGrowRulerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected twelve-mode growth bank for the once
chosen deepest B master. Its two finite codecs are the exact
native physical scratch/keeper views, not supplied callbacks. -/
def texActualRootSelectedEpochGrowRulerTableMaterial {a base p h : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h) : Table 12 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  texActualRootEpochGrowRulerTableMaterial
    (texActualRootMasterToScratchCodecMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hr hg)
    (texActualRootScratchToMasterCodecMaterial ha hA hp hbase h0 hc hb hB hd hr hg)

theorem texActualRootSelectedEpochGrowRulerMaterial {a base p h : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i<2*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let R:=run T seed
    let paid:=(N+N)+(rulerDoubleCost N)+1
    let out:=R paid
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    TexEpochMeasuredBankCut T seed paid 11 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<2*N,let w:=master (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=2*N)) ∧
    (∀ t≤paid,∀ z,texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((R t).tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z) ∧
      unitRulerOld hbase (master ((R t).tapeB z))=unitRulerOld hbase (master (c.tapeB z))) ∧
    paid=7*N+2 :=by
  intro T seed R paid out master
  let C:=texActualRootMasterToScratchCodecMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hr hg
  let D:=texActualRootScratchToMasterCodecMaterial ha hA hp hbase h0 hc hb hB hd hr hg
  have real : rulerSourceCertified C N (texActualRootSwapCfgMaterial c) :=
    ⟨fun i hi=>(chart i hi).1,fun i hi=>(chart i hi).2⟩
  exact texActualRootEpochGrowRulerMaterial C D (fun _=>rfl) (fun _=>rfl) c N positive entry real
    ownsA ownsB writesA writesB grantA grantB

end TwoTapes.Physical.Preparation
