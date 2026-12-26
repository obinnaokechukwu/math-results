module
public import WindowTexActualEpochSaveIncomingLaneSigned
public import WindowTexActualMirrorSignedSaveMeasuredRawControlMaterial
public import WindowTexActualFirstChildTemplateLensMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original literal two-mode first selected displacement
mirror, on the current true selected allocator A and actual
shared B. The already charged order13 authors the selected
validity prefix; the genuine short high field ends the scan.
Only the designated local B lane receives filler/validity. -/
def texActualSelectedFirstDisplacementMirrorTableMaterial {a p b k g r : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g) :
    Table 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
  texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg)
    (@texOriginalSaveIncomingLaneSignedTable p b (2*TexSelectedAllocatorFullA p a) k g hp hd hh hr E lane (fun _=>filler) F.pref F.cap filler .left)

/-- Exact paid mirror result with all physical control fields,
external guide, other lanes and outside band held. This
strengthens the older source-only nine-conjunct mirror result
using its genuine signed-save all-prefix outside/other-lane
receipts; no historical A carrier equality is assumed. -/
theorem texActualSelectedFirstDisplacementMirrorMeasuredMaterial {a p b k g r : Nat}
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B0 : Int) (m used : Nat) (mp : 0<m) (fit : used≤m) (entry : c.state=0)
    (atHigh : c.headB=B0+Int.ofNat (m-1))
    (template : ∀ i<m,let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=c.tapeA (c.headA+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i) ∧ writesB (B0+Int.ofNat i)) :
    let T:=@texActualSelectedFirstDisplacementMirrorTableMaterial a p b k g r hp ha hA hd hh hr E lane hg filler
    let R:=run T c
    let y:=R m
    let field:=fun w j=>@texSharedWindowLaneWord p b k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (m-1) ∧ y.headB=B0 ∧ y.tapeA=c.tapeA ∧
    (∀ i<m,field (y.tapeB (B0+Int.ofNat (m-1-i))) lane=(filler,decide (i<used))) ∧
    (∀ t≤m,∀ z,@texEpochMirrorRawControl p b hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z))=
      @texEpochMirrorRawControl p b hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ t≤m,∀ z,(∀ i<m,z≠B0+Int.ofNat i)→(R t).tapeB z=c.tapeB z) := by
  intro T R y field
  let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
  let raw:=@texOriginalSaveIncomingLaneSignedTable p b (2*TexSelectedAllocatorFullA p a) k g hp hd hh hr E lane (fun _=>filler) F.pref F.cap filler .left
  have address (i : Nat) (hi : i<m) : signedRulerAddress c.headB .left i=B0+Int.ofNat (m-1-i) := by
    have lim : i≤m-1 := by omega
    rw [atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub lim]
    omega
  have bLease (i : Nat) (hi : i<m) : ownsB (signedRulerAddress c.headB .left i) ∧
      writesB (signedRulerAddress c.headB .left i) := by
    rw [address i hi]
    exact leaseB _ (by omega)
  obtain ⟨early,mode,atA,atB,heldA,ink,other,visits,outside⟩:=
    @texEpochActualSaveIncomingLaneSigned (2*TexSelectedAllocatorFullA p a) p b k g r hp hd hh hr E lane hg (fun _=>filler) F.pref F.cap filler
      .left (by decide) c m used mp fit entry template ownsA ownsB writesB leaseA bLease
  have endB : y.headB=B0 := by
    have endEq : y.headB=signedRulerAddress c.headB .left (m-1) := atB
    rw [address (m-1) (by omega),Nat.sub_self] at endEq
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using endEq
  have same (t : Nat):=texOriginalFixedGuidePlaneOldRun (texEpochRecordGuidePos hg) raw c t
  have rawHeld:=@texActualMirrorSignedSaveMeasuredRawControlMaterial (2*TexSelectedAllocatorFullA p a) p b k g r
    hp hd hh hr E lane hg (fun _=>filler) F.pref F.cap filler .left (by decide) c m mp entry
    (fun i hi=>(template i hi).2) ownsA ownsB writesB leaseA bLease
  refine ⟨early,mode,atA,endB,heldA,?_,?_,?_,visits,other,?_⟩
  · intro i hi
    have h:=ink i hi
    rw [address i hi] at h
    by_cases yes : i<used
    · rw [ite_eq_left yes] at h
      exact h
    · rw [ite_eq_right yes] at h
      exact h
  · exact rawHeld
  · intro t z
    exact (same t).2 z
  · intro t ht z away
    apply outside t ht z
    intro i hi
    rw [address i hi]
    exact away _ (by omega)

end TwoTapes.Physical.Preparation
