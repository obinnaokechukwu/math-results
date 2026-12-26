module
public import WindowTexSlotNavPaintMeasuredPass
public import WindowUnaryRulerAlternation
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Write only the two once-installed moving-guide factors on B.
All logical lane data, record mark, underlying caller header and
original short fields remain byte-identical in the old word. The
last guide coordinate is a reserved local high wall; it is not a
logical data lane. -/
def texEpochInitialWindowGuidePut {k r b : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r)
    (phase : Fin 4) (w : Fin (TexEpochRecordGuideSize r*b))
    (low _hi : Bool) : Fin (TexEpochRecordGuideSize r*b) :=
  texEpochLaneGuidePutAll D hr
    (texEpochRecordLeftPut hr w (decide (phase=0) && low))
    (fun j=>if j.val<k then decide (phase=1) && low else decide (phase=2) && low)

theorem texEpochInitialWindowGuidePutFields {k r b : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (phase : Fin 4)
    (w : Fin (TexEpochRecordGuideSize r*b)) (low hi : Bool) :
    let y := texEpochInitialWindowGuidePut D hr phase w low hi
    texEpochRecordLeftRead hr y=(decide (phase=0) && low) ∧
    (∀ j,texEpochLaneGuideRead D hr y j=(if j.val<k then decide (phase=1) && low else decide (phase=2) && low)) ∧
    stationarySlotOld (texEpochRecordGuidePos hr) y=
      stationarySlotOld (texEpochRecordGuidePos hr) w := by
  intro y
  have left := texEpochRecordLeftPutFields hr w (decide (phase=0) && low)
  have guide := texEpochLaneGuidePutAllFields D hr
    (texEpochRecordLeftPut hr w (decide (phase=0) && low))
    (fun j=>if j.val<k then decide (phase=1) && low else decide (phase=2) && low)
  exact ⟨guide.2.1.trans left.1,guide.1,guide.2.2.1.trans left.2.2⟩

/-- One actual swapped original navigation painter: drive the
protected A short ruler, advance B according to the original paid pass,
and author only the current fixed-phase window guides. No run-time
width or offset appears in the physical table. -/
theorem texEpochInitialWindowGuidePass {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r)
    (phase : Fin 4) (loA hiA : Fin a→Bool) (firstPass lastPass : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (m : Nat) (pos : 0<m)
    (entry : c.state=0)
    (chart : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      loA x=decide (i=0) ∧ hiA x=decide (i+1=m))
    (ownsA ownsB writeB : Int→Prop)
    (readA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (readB : ∀ i≤(if lastPass then m-1 else m),ownsB (c.headB+Int.ofNat i))
    (writeGrant : ∀ i<m,writeB (c.headB+Int.ofNat i)) :
    let put := texEpochInitialWindowGuidePut D hr phase
    let bank := rulerSwapTable (texSlotNavPaintPassTable put loA hiA .right firstPass lastPass)
    let R := run bank c
    let y := R m
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (m-1) ∧
    y.headB=c.headB+Int.ofNat (if lastPass then m-1 else m) ∧
    y.tapeA=c.tapeA ∧
    (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let z:=c.headB+Int.ofNat i
      writeB z ∧
      texEpochRecordLeftRead hr (y.tapeB z)=(decide (phase=0) && (firstPass && decide (i=0))) ∧
      (∀ j,texEpochLaneGuideRead D hr (y.tapeB z) j=
        (if j.val<k then decide (phase=1) && (firstPass && decide (i=0)) else
          decide (phase=2) && (firstPass && decide (i=0))))) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (y.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) := by
  intro put bank R y
  let seed := rulerSwapCfg c
  let native := texSlotNavPaintPassTable put loA hiA .right firstPass lastPass
  let U := run native seed
  have chart' (i : Nat) (h : i<m) :
      let x:=seed.tapeB (signedRulerAddress seed.headB .right i)
      loA x=decide (i=0) ∧ hiA x=decide (i+1=m) := by
    simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using chart i h
  have readA' (i : Nat) (h : i<m) : ownsA (signedRulerAddress seed.headB .right i) := by
    simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using readA i h
  obtain ⟨early,mode,atB,atA,heldA,visits,ink,oldHeld,outside⟩ :=
    texSlotNavPaintMeasuredPass put (stationarySlotOld (texEpochRecordGuidePos hr))
      (fun w lo hi=>(texEpochInitialWindowGuidePutFields D hr phase w lo hi).2.2)
      loA hiA .right firstPass lastPass seed m pos entry chart'
      ownsB ownsA writeB readB writeGrant readA'
  have eq (t : Nat) : R t=rulerSwapCfg (U t) := by
    have swapBack : rulerSwapCfg seed=c := by cases c; rfl
    simpa only [swapBack] using rulerSwapRun native seed t
  have endEq : y=rulerSwapCfg (U m) := eq m
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [eq t]
    exact early t ht
  · rw [endEq]
    exact mode
  · rw [endEq]
    change (U m).headB=c.headA+Int.ofNat (m-1)
    change (U m).headB=signedRulerAddress c.headA .right (m-1) at atA
    rw [atA]
    simp [signedRulerAddress,Motion.delta]
  · rw [endEq]
    exact atB
  · rw [endEq]
    exact heldA
  · intro t ht
    rw [eq t]
    exact ⟨(visits t ht).2,(visits t ht).1⟩
  · intro i hi
    rw [endEq]
    obtain ⟨grant,painted⟩ := ink i hi
    change (U m).tapeA (c.headB+Int.ofNat i)=put (c.tapeB (c.headB+Int.ofNat i))
      (firstPass && decide (i=0)) (lastPass && decide (i+1=m)) at painted
    change writeB (c.headB+Int.ofNat i) ∧
      texEpochRecordLeftRead hr ((U m).tapeA (c.headB+Int.ofNat i))=(decide (phase=0) && (firstPass && decide (i=0))) ∧
      (∀ j : Fin (k+1),texEpochLaneGuideRead D hr ((U m).tapeA (c.headB+Int.ofNat i)) j=
        (if j.val<k then decide (phase=1) && (firstPass && decide (i=0)) else
          decide (phase=2) && (firstPass && decide (i=0))))
    rw [painted]
    obtain ⟨left,lane,_⟩ := texEpochInitialWindowGuidePutFields D hr phase
      (c.tapeB (c.headB+Int.ofNat i)) (firstPass && decide (i=0)) (lastPass && decide (i+1=m))
    exact ⟨grant,left,lane⟩
  · intro z
    rw [endEq]
    exact oldHeld z
  · intro z no
    rw [endEq]
    exact outside z no

end TwoTapes.Physical.Preparation
