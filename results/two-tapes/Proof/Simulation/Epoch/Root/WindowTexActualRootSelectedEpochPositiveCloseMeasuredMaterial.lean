module
public import WindowTexActualRootSelectedEpochPositiveCloseStaticMaterial
public import WindowTexActualRootSelectedEpochPositiveCloseMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual positive-close measured cut on the literal
selected master ABI bank. Installer sees the same finite local
entry and terminal as this measured run. -/
theorem texActualRootSelectedEpochPositiveCloseMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw (UnitRulerB base))))
    (N : Nat) (center : Fin k → Int) (value : Fin k → Int → Fin g×Bool)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z) j=decide (z=center j-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (seed.tapeB (seed.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=0))
    (columns : ∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (seed.tapeB (seed.headB+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (seed.headB+Int.ofNat i))
    (tracks : 0<k) (entry : seed.state=0) (aHome : seed.headA=0) (positive : 0<N)
    (ruler : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (seed.tapeB (seed.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) :
    let T:=texActualRootSelectedEpochPositiveCloseStaticMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    ∃ paid,paid≤14*N+2+k*(18*N+3)+(3*N+2) ∧
      TexEpochMeasuredBankCut T.table (phaseSpliceView T.entry seed) paid T.stop ownsA ownsB ∧
      let out:=run T.table (phaseSpliceView T.entry seed) paid
      out.headA=0 ∧ out.headB=seed.headB ∧ out.tapeB=seed.tapeB ∧
      (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0) ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (seed.tapeA z) j) :=by
  intro T
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let B:=texActualRootSelectedEpochPositiveCloseBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high
  have sameSeed : B.enter seed=phaseSpliceView T.entry seed:=
    texActualRootSelectedEpochPositiveCloseEnterViewMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E seed
  obtain ⟨paid,bound,cut,headA,headB,heldB,tag,guide,cols,outside⟩:=
    texActualRootSelectedEpochPositiveCloseMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high seed N center value
      minCenter maxCenter guideChart endChart leftChart columns ownsA ownsB writesA grantA grantB tracks entry aHome positive ruler
  have cut' : TexEpochMeasuredBankCut B.table (B.enter seed) paid B.stop ownsA ownsB:=cut
  have cutT : TexEpochMeasuredBankCut T.table (phaseSpliceView T.entry seed) paid T.stop ownsA ownsB:=by
    change TexEpochMeasuredBankCut B.table (phaseSpliceView T.entry seed) paid B.stop ownsA ownsB
    exact Eq.mp (congrArg (fun x=>TexEpochMeasuredBankCut B.table x paid B.stop ownsA ownsB) sameSeed) cut'
  let outB:=run B.table (B.enter seed) paid
  let out:=run T.table (phaseSpliceView T.entry seed) paid
  have eq : outB=out:=congrArg (fun c=>run B.table c paid) sameSeed
  refine ⟨paid,bound,cutT,?_,?_,?_,?_,?_,?_,?_⟩
  · change out.headA=0
    rw [←eq]
    exact headA
  · change out.headB=seed.headB
    rw [←eq]
    exact headB
  · change out.tapeB=seed.tapeB
    rw [←eq]
    exact heldB
  · intro z lo hi
    change stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0
    rw [←eq]
    exact tag z lo hi
  · intro z
    change texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=_
    rw [←eq]
    exact guide z
  · intro j i hi
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=_
    rw [←eq]
    exact cols j i hi
  · intro j z ext
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=_
    rw [←eq]
    exact outside j z ext

end TwoTapes.Physical.Preparation
