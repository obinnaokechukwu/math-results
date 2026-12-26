module
public import WindowTexActualPhysicalMeasuredGeometryTransportMaterial
public import WindowTexActualFixedGuidePlanePrimitiveProjectionMaterial
public import WindowTexRefinedActualReverseExpandedPlacement
public import WindowTexRefinedActualBpClearGuidedPlacement
public import WindowTexActualReversePhysicalBVisitMaterial
public import WindowTexRefinedActualFullBpPut
public import WindowTexActualEpochClearGuidesOnMeasuredRows
import Lean.Elab.Tactic.Omega
public import WindowTexActualReverseBpPhysicalCorridorMaterial
public import WindowTexActualFixedGuidePlanePrimitiveRetagMaterial
public import WindowTexActualReverseExpandedPlacementOnRetaggedSeedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualReverseBpClearMeasuredGeometryMaterial {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (seed : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (paid width : Nat) (stop : Fin q)
    (ownsA : Int→Prop)
    (guided T : Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (project : TexEpochGuideRowsProject hg raw guided)
    (actual : T=texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided)
    (independent : TexRefinedPlacementBIndependent raw)
    (measured : ReadOnlyBankRun raw
      (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) seed)
      paid stop seed.headA (seed.headB-Int.ofNat width)
      ownsA (fun z=>∃ i≤width,z=seed.headB-Int.ofNat i)) :
    let R := run T seed
    let out := R paid
    out.state=stop ∧
    (∀ t<paid,(R t).state≠stop) ∧
    out.headA=seed.headA ∧ out.headB=seed.headB-Int.ofNat width ∧ out.tapeA=seed.tapeA ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ∃ i≤width,(R t).headB=seed.headB-Int.ofNat i := by
  intro R out
  let oldSeed := texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) seed
  have same : ∀ t,(run T seed t).state=(run raw oldSeed t).state ∧
      (run T seed t).tapeA=(run raw oldSeed t).tapeA ∧
      (run T seed t).headA=(run raw oldSeed t).headA ∧
      (run T seed t).headB=(run raw oldSeed t).headB := by
    rw [actual]
    exact texRefinedActualBpClearGuidedPlacementHeads hg h0 hc hb hp hB hbody hret raw guided project independent seed
  have oldA := @texActualFixedGuidePlaneOldProjectTapeA q a (TexFixedArithFullB p b)
    (TexEpochRecordGuideSize g) (texEpochRecordGuidePos hg) seed
  have result := @texActualPhysicalMeasuredGeometryTransportMaterial q a (TexFixedArithFullB p b)
    (TexEpochRecordGuideSize g*TexFixedArithFullB p b) raw T oldSeed seed paid width stop ownsA oldA same measured
  exact result

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texRefinedActualBpClearEchoHoldsOuter {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (c : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let guided := texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let T := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
    ∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((run T c t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z) := by
  intro guided T
  apply texRefinedBObservationRunMaterial T c (stationarySlotPayload (h:=TexFixedArithFullB p b) (texEpochRecordGuidePos hg))
  intro q x y
  unfold T texRefinedActualBpClearGuidedRow guided texOriginalFixedGuidePlaneOldTable
  dsimp only
  rw [stationarySlotPayload_word,stationarySlotPayload_word]

theorem texActualReverseBpClearGenericMeasuredMaterial {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (seed : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (paid width : Nat) (stop : Fin q)
    (ownsA ownsB writeGuide : Int→Prop)
    (leaseB : ∀ i≤width,ownsB (seed.headB-Int.ofNat i))
    (writes : ∀ i≤width,writeGuide (seed.headB-Int.ofNat i))
    (independent : TexRefinedPlacementBIndependent raw)
    (measured : ReadOnlyBankRun raw
      (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) seed)
      paid stop seed.headA (seed.headB-Int.ofNat width)
      ownsA (fun z=>∃ i≤width,z=seed.headB-Int.ofNat i)) :
    let guided := texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let T := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
    let R := run T seed
    let out := R paid
    out.state=stop ∧
    (∀ t<paid,(R t).state≠stop) ∧
    out.headA=seed.headA ∧ out.headB=seed.headB-Int.ofNat width ∧ out.tapeA=seed.tapeA ∧
    (∀ i<width,∃ t<paid,(R t).headB=seed.headB-Int.ofNat i ∧ writeGuide (R t).headB) ∧
    (∀ i<width,texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
      (out.tapeB (seed.headB-Int.ofNat i))=0) ∧
    (∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (seed.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<paid,writeGuide (R t).headB) ∧
    ∀ z,z<seed.headB-Int.ofNat width ∨ seed.headB<z → out.tapeB z=seed.tapeB z := by
  intro guided T R out
  have project : TexEpochGuideRowsProject hg raw guided := texEpochEchoGuideLiftProjects hg raw
  have actual : T=texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided := rfl
  obtain ⟨mode,early,headA,headB,words,bound⟩ :=
    texActualReverseBpClearMeasuredGeometryMaterial hg h0 hc hb hp hB hbody hret
      raw seed paid width stop ownsA guided T project actual independent measured
  have exactB : (R paid).headB=seed.headB-Int.ofNat width := headB
  have allBound : ∀ t≤paid,ownsA (R t).headA ∧
      ∃ i≤width,(R t).headB=seed.headB-Int.ofNat i := bound
  obtain ⟨visit,owned,author,exterior⟩ :=
    texActualReverseBpPhysicalCorridorMaterial T seed paid width ownsA ownsB writeGuide exactB allBound leaseB writes
  refine ⟨mode,early,headA,headB,words,visit,?_,?_,owned,author,exterior⟩
  · intro i inside
    obtain ⟨t,ht,atI,_⟩ := visit i inside
    exact texRefinedActualBpClearGuidedVisited hg h0 hc hb hp hB hbody hret guided seed paid _
      ⟨t,ht,atI⟩
  · exact texRefinedActualBpClearEchoHoldsOuter hg h0 hc hb hp hB hbody hret raw seed

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual return reverse short+long measured corridor, with
the already-fixed outer guide echoed and the inner Bp guide zeroed
at every real scanned address. Starting at actual Bc−2, lands at
headerEnd on the actual A home. The final landing is left for the
original header-return row; every strictly higher cell was scanned. -/
theorem texRefinedActualReverseExpandedBpClearMeasured {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n L m : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) (_entry : c.state=0)
    (mp : 0<m) (fit : m≤L)
    (long : ∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB writeGuide : Int→Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤((n+2)*m-1)+4*L,ownsB (c.headB-Int.ofNat i))
    (writes : ∀ i≤((n+2)*m-1)+4*L,writeGuide (c.headB-Int.ofNat i)) :
    let raw := texRefinedActualReverseExpandedPlacement (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
    let guided := texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let T := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
    let seed : Configuration (4*(n+2)+16) a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
      ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let paid := (n+2)*(m+m)+4*(L+L)
    let width := ((n+2)*m-1)+4*L
    let R := run T seed
    let out := R paid
    out.state=⟨4*(n+2)+16-1,by omega⟩ ∧
    (∀ t<paid,(R t).state≠⟨4*(n+2)+16-1,by omega⟩) ∧
    out.headA=c.headA ∧ out.headB=c.headB-Int.ofNat width ∧ out.tapeA=c.tapeA ∧
    (∀ i<width,∃ t<paid,(R t).headB=c.headB-Int.ofNat i ∧ writeGuide (R t).headB) ∧
    (∀ i<width,texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
      (out.tapeB (c.headB-Int.ofNat i))=0) ∧
    (∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (seed.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<paid,writeGuide (R t).headB) ∧
    ∀ z,z<c.headB-Int.ofNat width ∨ c.headB<z → out.tapeB z=c.tapeB z := by
  intro raw guided T seed paid width R out
  let oldSeed := texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) seed
  have fields := @texActualFixedGuidePlanePrimitiveRetagFields 2 (4*(n+2)+16) a
    (TexFixedArithFullB p b) (TexEpochRecordGuideSize g) (texEpochRecordGuidePos hg)
    c (0 : Fin (4*(n+2)+16))
  have oldEntry : oldSeed.state=0 := fields.1
  have oldA : oldSeed.tapeA=c.tapeA := fields.2.1
  have oldHA : oldSeed.headA=c.headA := fields.2.2.1
  have oldHB : oldSeed.headB=c.headB := fields.2.2.2
  have long' (i : Nat) (hi : i<L) : let w:=oldSeed.tapeA (oldSeed.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L) := by
    rw [oldA,oldHA]
    exact long i hi
  have short' (i : Nat) (hi : i<m) : let w:=oldSeed.tapeA (oldSeed.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m) := by
    rw [oldA,oldHA]
    exact short i hi
  have ownA (i : Nat) (hi : i<L) : ownsA (oldSeed.headA+Int.ofNat i) := by
    rw [oldHA]
    exact leaseA i hi
  let scopedB : Int→Prop := fun z=>∃ i≤width,z=c.headB-Int.ofNat i
  have ownB (i : Nat) (hi : i≤width) : scopedB (oldSeed.headB-Int.ofNat i) :=
    ⟨i,hi,by rw [oldHB]⟩
  have independent : TexRefinedPlacementBIndependent raw :=
    texRefinedActualReverseExpandedPlacementIndependent (a:=a)
      (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
  have measured := @texActualReverseExpandedPlacementOnRetaggedSeedMaterial a (TexFixedArithFullB p b)
    n L m longLo longHi shortLo shortHi oldSeed oldEntry mp fit long' short' ownsA scopedB ownA ownB
  let stop : Fin (4*(n+2)+16) := ⟨4*(n+2)+16-1,by omega⟩
  have measured' : ReadOnlyBankRun raw oldSeed paid stop c.headA (c.headB-Int.ofNat width) ownsA scopedB := by
    rw [←oldHA,←oldHB]
    exact measured
  have result := texActualReverseBpClearGenericMeasuredMaterial hg h0 hc hb hp hB hbody hret
    raw seed paid width stop ownsA ownsB writeGuide leaseB writes independent measured'
  exact result

end TwoTapes.Physical.Preparation
