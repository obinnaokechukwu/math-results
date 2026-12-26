module
public import WindowTexActualInitialMovingReadyTableMaterial
public import WindowTexActualMovingNextSlotShortDatumMaterial
public import WindowTexActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real next unused A slot short author from B short high.
All current incoming glyph/valid tuples remain unchanged:
the actual lower short setter's exact outer p field factors
are used on every genuinely painted cell. -/
theorem texActualInitialMovingFreshShortAtHighMaterial {p a b k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (loB hiB : Fin b → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (B0 Bc : Int) (m : Nat) (mp : 0<m) (atHigh:c.headB=Bc-2) (align:B0+Int.ofNat (m-1)=Bc-2)
    (chart : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0)∧hiB w=decide (i+1=m))
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let T:=texActualInitialMovingFreshShortAtHighTableMaterial hw ha hA hp loB hiB
    let seed:=phaseSpliceOldCfg 4 c
    let R:=run T seed
    let y:=R (3*m)
    TexOriginalMeasuredWriteBank T seed (3*m) y ownsA ownsB ∧ y.state=5 ∧
    y.headA=c.headA ∧ y.headB=Bc-2 ∧ y.tapeB=c.tapeB ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro T seed R y
  let short:=texActualMovingNextSlotShortPutMaterial hw ha hA hp
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let shortRead:=texActualDetectorFixedShortRead hp ha hA
  let low:=fun w=>rulerLowBit (shortRead w)
  let high:=fun w=>rulerHighBit (shortRead w)
  have keep(w l h):nav (short w l h)=nav w:=(texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1
  have rdLow(w l h):low (short w l h)=l:=by
    change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (texActualMovingNextSlotShortPutMaterial hw ha hA hp w l h))=_
    rw [(texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1]
    exact (rulerTwoBitsRead _ _).1
  have rdHigh(w l h):high (short w l h)=h:=by
    change rulerHighBit (texActualDetectorFixedShortRead hp ha hA (texActualMovingNextSlotShortPutMaterial hw ha hA hp w l h))=_
    rw [(texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1]
    exact (rulerTwoBitsRead _ _).2
  obtain ⟨early,pose,visits,paint,shortChart,navHeld,outside,_⟩:=
    texOriginalParentActuallyRepaintsSlotAndBothHome short nav low high keep rdLow rdHigh loB hiB c B0 m
      (by decide : 0<1) mp entry (atHigh.trans align.symm) chart ownsA ownsB writesA
      (fun i hi=>leaseA i (by simpa using hi)) leaseB
  have clock:1*m+(1*m+(if (1:Nat)%2=0 then 1 else m))=3*m:=by simp; omega
  rw [clock] at early pose visits paint shortChart navHeld outside
  have mode:y.state=5:=congrArg Configuration.state pose
  refine ⟨⟨by rw [mode]; exact early,rfl,fun t ht=>(visits t ht).2⟩,mode,congrArg Configuration.headA pose,
    (congrArg Configuration.headB pose).trans align,congrArg Configuration.tapeB pose,?_,navHeld,?_,?_⟩
  · intro i hi
    have h:=shortChart i (by simpa using hi)
    rw [Nat.one_mul] at h
    change low (y.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (y.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)
    exact h
  · intro z j
    by_cases inside:∃ i<m,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=inside
      have wrote:y.tapeA (c.headA+Int.ofNat i)=short (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=1*m)):=paint i (by simpa using hi)
      exact (congrArg (fun w=>texEpochIncomingSlotDatum hp E w j) wrote).trans (texActualMovingNextSlotShortPutDatumMaterial hw ha hA hp E _ _ _ j)
    · have off:y.tapeA z=c.tapeA z:=outside z (fun i hi eq=>inside ⟨i,by simpa using hi,eq⟩)
      exact congrArg (fun w=>texEpochIncomingSlotDatum hp E w j) off
  · intro z ne; exact outside z (fun i hi=>ne i (by simpa using hi))

end TwoTapes.Physical.Preparation
