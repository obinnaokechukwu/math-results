module
public import WindowTexActualEpochUnitRootCloseProductColumnMaterial
public import WindowTexActualEpochUnitRootCloseObservedRawTwelveMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed unit close bank on the same common product A
and deepest master-containing B chosen for the opener. -/
def texActualEpochUnitRootCloseMasterProductTwelveTableMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (E : Fin p≃(Fin k → Fin g×Bool)) :
    Table 12 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  texActualEpochUnitRootCloseRawTwelveTableMaterial (texActualEpochUnitRootCloseProductColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E)

theorem texActualEpochUnitRootCloseMasterProductTwelveMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool)) (E : Fin p≃(Fin k → Fin g×Bool))
    (c : Configuration 12 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (entry : c.state=0) (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z∧writesA z)
    (leaseB : ∀ i≤4,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
    let R:=run T c
    let out:=R 11
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E
    TexEpochMeasuredBankCut T c 11 (11:Fin 12) ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<5,∀ j,readA (out.tapeA (c.headA-2+Int.ofNat i)) j=readB (c.tapeB (c.headB+Int.ofNat i)) j) ∧
    (∀ t≤11,(R t).tapeB=c.tapeB) ∧ (∀ z,guideA (out.tapeA z)=guideA (c.tapeA z)) ∧
    (∀ z,z<c.headA-2 ∨ c.headA+2<z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesA z → out.tapeA z=c.tapeA z :=by
  intro T R out readA guideA readB
  let put:=texActualEpochUnitRootCloseProductColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E
  exact texActualEpochUnitRootCloseObservedRawTwelveMeasuredMaterial put readA guideA readB
    (fun x y=>texActualEpochUnitRootCloseProductColumnFieldsMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E x y)
    c entry ownsA ownsB writesA leaseA leaseB

end TwoTapes.Physical.Preparation
