module
public import WindowTexActualRootSelectedPermanentGuideFieldsMaterial
public import WindowTexActualVirtualRecordAndRoundMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal finite input embedding in the actual common permanent
tuple times epoch-guide code. Initial ordinary glyph is on virtual
tape zero, other glyphs blank, all actual virtual head and alignment
guide bits false. This finite alphabet representation is not a
physical scan along the ordinary input. The origin head mark is
authored by the separate genuine paid first row. -/
def texActualEpochRootProductOrdinaryInputWordMaterial {perm guides p k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (cold : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))) (blank x : Fin g) :
    Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) :=
  texActualRootSelectedDeepAReplaceMaterial ha0 hN hw ha hA hp cold
    (texActualEpochPermanentGuidePackMaterial EP EG (fun j=>((if j.val=0 then x else blank),false)) (fun _=>false))

theorem texActualEpochRootProductOrdinaryInputFieldsMaterial {perm guides p k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (cold : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))) (blank x : Fin g) :
    let out:=texActualEpochRootProductOrdinaryInputWordMaterial ha0 hN hw ha hA hp EP EG cold blank x
    (∀ j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP out j=
      ((if j.val=0 then x else blank),false)) ∧
    (∀ j,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG out j=false) := by
  intro out
  let value:=texActualEpochPermanentGuidePackMaterial EP EG (fun j=>((if j.val=0 then x else blank),false)) (fun _=>false)
  have deep : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp out=value :=
    (texActualRootSelectedDeepAReplaceFieldsMaterial ha0 hN hw ha hA hp cold value).1
  have fields:=texActualEpochPermanentGuidePackFieldsMaterial EP EG (fun j=>((if j.val=0 then x else blank),false)) (fun _=>false)
  have permanent : texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP out=
      (fun j=>((if j.val=0 then x else blank),false)) :=
    (congrArg (texActualEpochPermanentReadMaterial EP) deep).trans fields.1
  have guide : texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG out=(fun _=>false) :=
    (congrArg (texActualEpochGuideReadMaterial EG) deep).trans fields.2
  exact ⟨congrFun permanent,congrFun guide⟩

end TwoTapes.Physical.Preparation
