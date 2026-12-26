module
public import WindowTexActualEpochUnitRootStationaryReadColumnMaterial
public import WindowTexActualEpochRootRecordEndSetterMaterial
public import WindowTexActualRootEpochMasterBMaterial
public import WindowTexActualRootDeepBRecordObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A genuine deep master write leaves the originally selected
stationary tuple, independent end and left flags, all outer lane
guides and actual original header token unchanged. Derive these
precise observations from the native deep-field and upper-record
lenses, rather than an equality of the changed whole raw word. -/
theorem texActualEpochUnitRootMasterPutColumnFieldsMaterial {base p h k g : Nat}
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (E : Fin p≃(Fin k → Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) :
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let out:=texActualRootEpochMasterBPutMaterial hbase h0 hc hb hp hB hd hr hg w true true
    (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E out j=texActualSharedUnitLaneMaterial hp hd hh hr gr E w j) ∧
    texActualEpochRootRecordEndReadMaterial hd hh hr hg out=texActualEpochRootRecordEndReadMaterial hd hh hr hg w ∧
    texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w ∧
    (∀ j,texEpochLaneGuideRead D hg out j=texEpochLaneGuideRead D hg w j) ∧
    texActualSharedUnitTokenMaterial hr gr out=texActualSharedUnitTokenMaterial hr gr w ∧
    rulerLowBit (unitRulerBits (read out))=true ∧ rulerHighBit (unitRulerBits (read out))=true := by
  intro gr read out
  let v:=unitRulerPack hbase (unitRulerOld hbase (read w)) (rulerTwoBits true true)
  have sameRecord : texActualRootDeepBRecordObserverMaterial hp hd hr (stationarySlotOld gr out)=
      texActualRootDeepBRecordObserverMaterial hp hd hr (stationarySlotOld gr w) :=
    texActualRootDeepBReplaceKeepsRecordObserverMaterial h0 hc hb hp hB hd hr hg w v
  have f:=texActualRootEpochMasterBPutFieldsMaterial hbase h0 hc hb hp hB hd hr hg w true true
  have payload : stationarySlotPayload gr out=stationarySlotPayload gr w :=f.2.2.2
  have dataEq : stationaryTaggedSlotData hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr out)))=
      stationaryTaggedSlotData hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w))) :=
    congrArg Prod.fst sameRecord
  have edgeEq : texActualEpochRootRecordEndReadMaterial hd hh hr hg out=
      texActualEpochRootRecordEndReadMaterial hd hh hr hg w :=
    congrArg (fun q=>q.2.1) sameRecord
  have tokenBits : unitRulerBits (unitRulerOld hr (stationarySlotOld gr out))=
      unitRulerBits (unitRulerOld hr (stationarySlotOld gr w)) :=
    congrArg (fun q=>q.2.2.2.2.1) sameRecord
  have tokenEq : texActualSharedUnitTokenMaterial hr gr out=texActualSharedUnitTokenMaterial hr gr w :=by
    unfold texActualSharedUnitTokenMaterial
    rw [tokenBits]
  have leftEq : texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w :=by
    unfold texEpochRecordLeftRead
    change decide (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload gr out)=(1:Fin 2))=
      decide (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload gr w)=(1:Fin 2))
    rw [payload]
  have guidesEq (j : Fin (k+1)) : texEpochLaneGuideRead D hg out j=texEpochLaneGuideRead D hg w j :=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    change D.symm (stationarySlotOld (by decide : 0<2) (stationarySlotPayload gr out)) j=
      D.symm (stationarySlotOld (by decide : 0<2) (stationarySlotPayload gr w)) j
    rw [payload]
  exact ⟨fun j=>congrArg (fun x=>E x j) dataEq,edgeEq,leftEq,guidesEq,tokenEq,f.1,f.2.1⟩

/-- The fixed unit opener's first paid record write also authors
both endpoints of the singleton master ruler at D0. This is
not a new tick, and no other column is used as a master endpoint. -/
def texActualEpochUnitRootMasterColumnPutMaterial {a base p h k g : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (readA : Fin a → (Fin k → Fin g×Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p a)) (y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (first : Bool) (edge : Fin 2) : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let before:=texActualEpochUnitRootStationaryReadColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg D readA E x y first edge
  if first then texActualRootEpochMasterBPutMaterial hbase h0 hc hb hp hB hd hr hg before true true else before

theorem texActualEpochUnitRootMasterColumnFieldsMaterial {a base p h k g : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (readA : Fin a → (Fin k → Fin g×Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (x : Fin (2*TexSelectedAllocatorFullA p a)) (y : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (first : Bool) (edge : Fin 2) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualEpochUnitRootMasterColumnPutMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D readA E x y first edge
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E out j=
      readA (texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)) j) ∧
    texActualEpochRootRecordEndReadMaterial hd hh hr hg out=edge ∧ texEpochRecordLeftRead hg out=first ∧
    (∀ j,texEpochLaneGuideRead D hg out j=false) ∧ texActualSharedUnitTokenMaterial hr gr out=false ∧
    (first=true → rulerLowBit (unitRulerBits (master out))=true ∧ rulerHighBit (unitRulerBits (master out))=true) :=by
  intro gr out master
  let before:=texActualEpochUnitRootStationaryReadColumnPutMaterial ha0 hN hw ha hA hp hd hh hr hg D readA E x y first edge
  obtain ⟨cols,tag,left,guides,zero,_,_,_,_⟩:=texActualEpochUnitRootStationaryReadColumnFieldsMaterial ha0 hN hw ha hA hp hd hh hr hg D readA E x y first edge
  cases first with
  | false =>
    have eq : out=before :=rfl
    rw [eq]
    exact ⟨cols,tag,left,guides,zero,fun impossible=>False.elim (Bool.noConfusion impossible)⟩
  | true =>
    have eq : out=texActualRootEpochMasterBPutMaterial hbase h0 hc hb hp hB hd hr hg before true true :=rfl
    rw [eq]
    obtain ⟨data,endKeep,leftKeep,guideKeep,tokenKeep,low,high⟩:=
      texActualEpochUnitRootMasterPutColumnFieldsMaterial hbase h0 hc hb hp hB hd hh hr hg D E before
    exact ⟨fun j=>(data j).trans (cols j),endKeep.trans tag,leftKeep.trans left,
      fun j=>(guideKeep j).trans (guides j),tokenKeep.trans zero,fun _=>⟨low,high⟩⟩

end TwoTapes.Physical.Preparation
