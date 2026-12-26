module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The once-added physical guide digit is itself part of the
old word of the concrete extended arithmetic counter. Writing
the actual inner digit cannot alter that external guide. -/
def texActualOuterGuideSlotCounterLens {r b raw : Nat} (gr : 0<r)
    (F : TexSlotCounterLens b raw) : TexSlotCounterLens (r*b) (r*raw) where
  digit w := F.digit (stationarySlotOld gr w)
  put w v := stationarySlotWord (stationarySlotPayload gr w)
    (F.put (stationarySlotOld gr w) v)
  lo w := F.lo (stationarySlotOld gr w)
  hi w := F.hi (stationarySlotOld gr w)
  oldWord w := stationarySlotWord (stationarySlotPayload gr w)
    (F.oldWord (stationarySlotOld gr w))
  digitPut w v := by
    rw [stationarySlotOld_word,F.digitPut]
  loPut w v := by
    rw [stationarySlotOld_word,F.loPut]
  hiPut w v := by
    rw [stationarySlotOld_word,F.hiPut]
  oldPut w v := by
    rw [stationarySlotPayload_word,stationarySlotOld_word,F.oldPut]

theorem texActualOuterGuideSlotCounterLensReadback {r b raw : Nat} (gr : 0<r)
    (F : TexSlotCounterLens b raw) (w : Fin (r*b)) :
    let G := texActualOuterGuideSlotCounterLens gr F
    stationarySlotPayload gr (G.oldWord w)=stationarySlotPayload gr w ∧
    stationarySlotOld gr (G.oldWord w)=F.oldWord (stationarySlotOld gr w) := by
  intro G
  exact ⟨stationarySlotPayload_word gr _ _,stationarySlotOld_word gr _ _⟩

/-- The observation factor required by the actual guide-aware
return bank: both the complete exterior guide and any authentic
inner observation already factored through F.oldWord. -/
theorem texActualOuterGuideSlotCounterLensObservation {r b raw : Nat} {α : Type}
    (gr : 0<r) (F : TexSlotCounterLens b raw)
    (E : Fin b → α) (R : Fin raw → α)
    (factor : ∀ w,E w=R (F.oldWord w)) (w : Fin (r*b)) :
    let G := texActualOuterGuideSlotCounterLens gr F
    (E (stationarySlotOld gr w),stationarySlotPayload gr w)=
      (R (stationarySlotOld gr (G.oldWord w)),stationarySlotPayload gr (G.oldWord w)) := by
  intro G
  obtain ⟨guide,old⟩ := texActualOuterGuideSlotCounterLensReadback gr F w
  rw [guide,old,factor]

end TwoTapes.Physical.Preparation
