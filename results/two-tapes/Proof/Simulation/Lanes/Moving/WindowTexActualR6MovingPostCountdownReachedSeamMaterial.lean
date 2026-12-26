module
public import WindowTexActualR6MovingPostFourPieceMaterial
public import WindowTexActualR6EpochSentinelMovingPostQuietWorkMaterial
public import WindowTexActualR6ConcreteMovingPostBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact concrete countdown inlet at the genuinely reached global
failed/last flag terminal. The already attained A/B heads and tapes
are viewed in the local old configuration; no future chart, clear,
or extra paid tick is introduced. -/
theorem texActualR6CountdownStartOfReachedMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (reached:Configuration Q a b)
    (mode:reached.state=lift (texActualR6MovingPostCountdownEntryMaterial q W width)) :
    texActualMovingRetagCfgMaterial (fun i:Fin 17=>lift (texActualR6PostOutputModeMaterial W width C 3 i))
      (texActualPostResetSeedMaterial (phaseSpliceView (0:Fin 2) reached))=reached := by
  change (⟨lift (texActualR6MovingPostCountdownEntryMaterial q W width),reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:
    Configuration Q a b)=reached
  rw [←mode]

/-- The actual one paid last-flag row uses the exact literal fixed
post bank, with physical untouched B and protected A. This is the
same native flag used by the original last-slot route. -/
theorem texActualR6ConcreteLastFlagMeasuredMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (entry:base.state=0) (Aj:Int) (atA:base.headA=Aj)
    (ownsA ownsB writesA:Int→Prop) (grant:ownsA Aj∧writesA Aj) (park:ownsB base.headB) :
    let C:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    let y:=run C.lastFlag base 1
    TexOriginalMeasuredWriteBank C.lastFlag base 1 y ownsA ownsB ∧ y.state=1 ∧
    y.headA=Aj ∧ y.headB=base.headB ∧ y.tapeB=base.tapeB ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA Aj)=1 ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (base.tapeA z)) ∧
    (∀ z,z≠Aj → y.tapeA z=base.tapeA z) := by
  exact texOriginalActualPostShiftFlagPaid false base entry Aj atA ownsA ownsB writesA grant park

end TwoTapes.Physical.Preparation
