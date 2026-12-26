module
public import WindowTexActualRootSelectedCloseAllLanesMaterial
public import WindowTexActualRootCloseOriginPrepareMaterial
public import WindowTexActualRootCloseFoldEntryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Retain exactly the real physical per-track close banks.
The independently authored outer origin scratch is created
at the actual returned root first, then every lane is copied. -/
def texActualRootSelectedClosingCopyBankMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool) :
    TexActualRootCloseFoldBankMaterial (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let banks:=texActualRootSelectedCloseLaneBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
  let F:=texActualRootCloseFoldBankMaterial banks (List.finRange k)
  let U:=texActualRootCloseOriginPrepareTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) low high
  ⟨38+F.count,phaseSpliceTable U F.table 37 (texActualRootCloseFoldEntryMaterial banks (List.finRange k)),
    fun c=>phaseSpliceOldCfg F.count (phaseSpliceView (0:Fin 38) c),phaseSpliceNewMode 38 F.stop⟩

theorem texActualRootSelectedClosingCopyCountMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool) :
    (texActualRootSelectedClosingCopyBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high).count=40+7*k :=by
  change 38+(texActualRootCloseFoldBankMaterial
    (texActualRootSelectedCloseLaneBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E) (List.finRange k)).count=_
  rw [texActualRootCloseFoldCountMaterial,List.length_finRange]
  omega

theorem texActualRootCloseFoldStopPositiveMaterial {k a b : Nat} (banks : Fin k→Table 7 a b) (lanes : List (Fin k))
    (positive : 0<lanes.length) : 0<(texActualRootCloseFoldBankMaterial banks lanes).stop.val :=by
  cases lanes with
  | nil => simp at positive
  | cons j rest =>
    change 0<(texActualRootCloseFoldBankMaterial banks rest).count+6
    omega

end TwoTapes.Physical.Preparation
