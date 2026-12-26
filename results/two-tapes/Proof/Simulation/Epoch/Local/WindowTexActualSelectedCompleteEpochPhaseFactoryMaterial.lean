module
public import WindowTexActualSelectedEpochGlobalPhaseFactoryMaterial
public import WindowTexActualRootSelectedEpochPositiveCloseBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact selected positive closing bank sees the genuine
protected deepest epoch master ruler, not a recursive scratch
ruler or independent guessed mark. Its returned finite mode
count/entry/stop come from the actual native closing bank. -/
def texActualSelectedEpochPositiveCloseBankOnMasterMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (_hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) :
    TexActualRootCloseFoldBankMaterial
      (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let read:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
  texActualRootSelectedEpochPositiveCloseBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
    (fun w=>rulerLowBit (unitRulerBits (read w))) (fun w=>rulerHighBit (unitRulerBits (read w)))

/-- All eight literal selected epoch banks now chosen at once,
including the actual permanent-copy positive closing and the
actual two-state forward header. The common selected T is
formed before any epoch executes. No dummy close or later
static program mutation. -/
def texActualSelectedCompleteEpochPhaseFactoryMaterial {perm guides base p h k g : Nat}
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
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    TexActualEpochGlobalPhaseTablesMaterial
      (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) pos.count close.count :=
  let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
  let read:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
  let count : close.count=44+7*k:=
    texActualRootSelectedEpochPositiveCloseCountMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
      (fun w=>rulerLowBit (unitRulerBits (read w))) (fun w=>rulerHighBit (unitRulerBits (read w)))
  let closeEntry : Fin close.count:=⟨0,by rw [count]; omega⟩
  texActualSelectedEpochGlobalPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last close.table closeEntry close.stop

theorem texActualSelectedCompleteEpochPhaseFactoryClosePinsMaterial {perm guides base p h k g : Nat}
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
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG E
    let T:=texActualSelectedCompleteEpochPhaseFactoryMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    let _read:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    T.positiveClose=close.table ∧ T.positiveCloseExit=close.stop ∧ close.count=44+7*k ∧
    ∀ c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)),
      (close.enter c).state=T.positiveCloseEntry :=by
  intro close T _read
  have count : close.count=44+7*k:=
    texActualRootSelectedEpochPositiveCloseCountMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
      (fun w=>rulerLowBit (unitRulerBits (_read w))) (fun w=>rulerHighBit (unitRulerBits (_read w)))
  exact ⟨rfl,rfl,count,fun _=>rfl⟩

end TwoTapes.Physical.Preparation
