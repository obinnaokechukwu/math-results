module
public import WindowTexActualEpochUnitRootOpenMasterProductTwelveMaterial
public import WindowTexActualEpochUnitRootCloseMasterProductTwelveMaterial
public import WindowTexActualRootSelectedEpochGrowRulerMaterial
public import WindowTexActualRootSelectedEpochPositiveOpenBankMaterial
public import WindowTexActualRootHeaderSeekLaunchMaterial
public import WindowTexActualRootSelectedUnaryHeaderGrowthMaterial
public import WindowTexActualEpochRootCallerAuthorMaterial
public import WindowTexActualRootHeaderForwardMaterial
public import WindowTexActualEpochUnitOpenAuthorMountedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One selected epoch phase factory on the actual common
product/master carrier. The actual authored unit open/close,
master doubling, unary-header increment + positive home-ready
loader, four-mode physical B-header seek, and three-mode caller
author occupy their existing named ranges. The positive close
remains an explicit genuine input until its measured construction;
the actual forward-header2 is the real token/last producing row.
No dummy bank is allocated.
The count/entry/terminal of the positive opener are those of
its exact actual static owner, not a guessed mode count. -/
def texActualSelectedEpochGlobalPhaseFactoryMaterial {perm guides base p h k g closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    Table closing A B → Fin closing → Fin closing →
      TexActualEpochGlobalPhaseTablesMaterial A B pos.count closing :=
  fun positiveClose closeEntry closeStop=>
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    {unitOpen:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
     unitClose:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
     positiveOpen:=pos.table
     positiveOpenEntry:=pos.entry
     positiveOpenExit:=pos.stop
     positiveClose:=positiveClose
     positiveCloseEntry:=closeEntry
     positiveCloseExit:=closeStop
     growRuler:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
     growHeader:=texActualRootHeaderSeekLaunchTableMaterial (texActualRootSelectedHeaderWriterMaterial hd hr hg)
     headerForward:=texActualRootHeaderForwardTableMaterial (texActualRootSelectedHeaderWriterMaterial hd hr hg)
     author:=texActualEpochRootCallerAuthorTableMaterial hd hr (texEpochRecordGuidePos hg)}

theorem texActualSelectedEpochGlobalPhaseFactoryColdPinsMaterial {perm guides base p h k g closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    ∀ (positiveClose : Table closing A B) (closeEntry closeStop : Fin closing),
    let F:=texActualSelectedEpochGlobalPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last positiveClose closeEntry closeStop
    let gr:=texEpochRecordGuidePos hg
    let unitOpen:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
    let unitClose:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
    texActualEpochUnitOpenAuthorPhasesMaterial hd hr gr {F with unitClose:=unitClose} unitOpen=F ∧
    F.positiveOpen=pos.table ∧ F.positiveOpenEntry=pos.entry ∧ F.positiveOpenExit=pos.stop ∧
    F.growRuler=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg ∧
    F.growHeader=texActualRootHeaderSeekLaunchTableMaterial (texActualRootSelectedHeaderWriterMaterial hd hr hg) ∧
    F.headerForward=texActualRootHeaderForwardTableMaterial (texActualRootSelectedHeaderWriterMaterial hd hr hg) :=by
  intro A B pos positiveClose closeEntry closeStop F gr unitOpen unitClose
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
