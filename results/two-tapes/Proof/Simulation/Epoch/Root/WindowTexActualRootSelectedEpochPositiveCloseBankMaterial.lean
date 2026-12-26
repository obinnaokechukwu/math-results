module
public import WindowTexActualRootSelectedClosingCopyBankMaterial
public import WindowTexActualRootScratchOriginHomeConsumeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected positive epoch close. The closing copy
controller is followed by only the genuine physical home and
origin-tag consumption bank. Its width is fixed by k alone. -/
def texActualRootSelectedEpochPositiveCloseBankMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    : TexActualRootCloseFoldBankMaterial (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let G:=texActualRootSelectedClosingCopyBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high
  let V:=texActualRootScratchOriginHomeConsumeTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
    (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)
  ⟨G.count+4,phaseSpliceTable G.table V G.stop 0,
    fun c=>phaseSpliceOldCfg 4 (G.enter c),phaseSpliceNewMode G.count 3⟩

theorem texActualRootSelectedEpochPositiveCloseCountMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    : (texActualRootSelectedEpochPositiveCloseBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high).count=44+7*k :=by
  change (texActualRootSelectedClosingCopyBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high).count+4=_
  rw [texActualRootSelectedClosingCopyCountMaterial]
  omega


end TwoTapes.Physical.Preparation
