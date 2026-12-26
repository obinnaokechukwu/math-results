module
public import WindowTexActualCausalStrictSlotAppendMeasuredQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The exact selected-parent edge relation, abstracted only over the fixed
parent fence and original stationary observer. This is the actual Work
edge required by the final physical I4 endpoint adapter. -/
def TexActualCausalParentPhysicalEdgeMaterial
    {q u v a b k g:Nat}{OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (D0:Int) (L:Nat)
    (fence proper:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (epochStart price exponent row slots j:Nat)
    (x y:(TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))×TexActualVirtualRecordMaterial k g)
    (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)):Prop :=
  let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
  Work (d.prePaid+2+d.postPaid+d.childPaid) x.1=some (y.1,d.rows) ∧
  texActualVirtualRun source (2^exponent) x.1.cursor x.2=some (y.2,d.reports) ∧
  texActualExpectedEvents source x.1.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
  (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→fence z) ∧
  TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots j x y d ∧
  (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→ ¬proper z) ∧
  (∀ i≤4*L,stationaryB (y.1.work.tape (1,D0+Int.ofNat i))=stationaryB (x.1.work.tape (1,D0+Int.ofNat i)))

/-- Actual no-child continuation, with independent original stationary
observer custody. The quiet event list belongs to the preceding slot.
A zero continuation is allowed only with the actual same state and rows. -/
def TexActualCausalParentPhysicalQuietMaterial
    {q u v a b k g:Nat}{OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (D0:Int) (L:Nat)
    (fence proper:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (x y:(TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))×TexActualVirtualRecordMaterial k g)
    (retire:Nat×List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))):Prop :=
  let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
  y.2=x.2 ∧
  Work retire.1 x.1=some (y.1,retire.2) ∧
  texActualPhysicalEventTrace retire.2=[] ∧
  (∀ t≤retire.1,∀ z rs,Work t x.1=some (z,rs)→fence z) ∧
  (∀ t<retire.1,∀ z rs,Work t x.1=some (z,rs)→ ¬proper z) ∧
  (∀ i≤4*L,stationaryB (y.1.work.tape (1,D0+Int.ofNat i))=stationaryB (x.1.work.tape (1,D0+Int.ofNat i)))

/-- The literal datum extension paid by a quiet stop: the same child,
reports and tree, the actual appended rows and added post clock. -/
def TexActualCausalParentPhysicalPatchMaterial {R G:Type}
    (d:TexActualCausalFrameSlotDatumMaterial R G) (retire:Nat×List R)
    (d':TexActualCausalFrameSlotDatumMaterial R G):Prop :=
  d'=⟨d.prePaid,d.childPaid,d.postPaid+retire.1,d.rows++retire.2,d.reports,d.tree⟩ ∧
  d'.prePaid+2+d'.postPaid=d.prePaid+2+d.postPaid+retire.1

/-- Patch the actual last strict-child edge by the attained quiet stop.
This is the exact append callback for the causal stopped prefix, with
the native parent-edge physical observer and the literal added tariff.
No additional recursive receipt or logical transition is selected. -/
theorem texActualCausalParentPhysicalQuietPatchMaterial
    {q u v a b k g:Nat}{OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (D0:Int) (L:Nat)
    (fence proper:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (epochStart price exponent row slots j:Nat)
    (p x y:(TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))×TexActualVirtualRecordMaterial k g)
    (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g))
    (retire:Nat×List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (edge:TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence proper read marked epochStart price exponent row slots j p x d)
    (quiet:TexActualCausalParentPhysicalQuietMaterial P source coins stationaryB D0 L fence proper x y retire):
    ∃ d',TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence proper read marked epochStart price exponent row slots j p y d' ∧
      TexActualCausalParentPhysicalPatchMaterial d retire d' :=by
  obtain ⟨work,virtual,events,allFence,child,avoid,station⟩:=edge
  obtain ⟨logicalEq,quietWork,quietTrace,quietFence,quietAvoid,quietStation⟩:=quiet
  let extended:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g):=
    ⟨d.prePaid,d.childPaid,d.postPaid+retire.1,d.rows++retire.2,d.reports,d.tree⟩
  have joined:=texActualCausalStrictSlotAppendMeasuredQuietMaterial P source coins read marked epochStart price exponent row slots j retire.1
    p.1 x.1 y.1 p.2 x.2 d retire.2 fence proper work quietWork quietTrace virtual events child allFence quietFence avoid quietAvoid
  obtain ⟨newWork,newVirtual,newEvents,newChild,newFence,newAvoid⟩:=joined
  have resultLogical:y=(y.1,x.2):=by
    exact Prod.ext rfl logicalEq
  refine ⟨extended,⟨newWork,?_,newEvents,newFence,?_,newAvoid,?_⟩,rfl,?_⟩
  · rw [logicalEq]
    exact newVirtual
  · rw [resultLogical]
    exact newChild
  · intro i hi
    exact (quietStation i hi).trans (station i hi)
  · change d.prePaid+2+(d.postPaid+retire.1)=d.prePaid+2+d.postPaid+retire.1
    omega

end TwoTapes.Physical.Preparation
