module
public import WindowTexActualFirstReturnEnteringCueRawPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual cue writing at every scanned old stationary address.
The visited field is the original entering raw logical mark,
not an independently supplied flag. Every untouched address
and the original record-left digit are preserved. -/
theorem texActualFirstReturnEnteringCueWrittenPrefixMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (chart : ∀ i<n,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i)))=decide (i+1=n))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<n,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnEnteringCueTableMaterial D hg mark recordEnd
    let R:=run T c
    let B:=fun i=>c.headB+Int.ofNat i
    ∀ t≤n,
      (∀ z,texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
      (∀ i<t,∀ j,texEpochLaneGuideRead D hg ((R t).tapeB (B i)) j=
        texActualFirstReturnEnteringCueBitsMaterial mark (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B i))) j) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=c.tapeB z) ∧
      (∀ z,¬writesB z → (R t).tapeB z=c.tapeB z) := by
  intro T R B t cap
  have raw:=texActualFirstReturnEnteringCueRawPrefixMaterial D hg mark recordEnd c n positive entry chart
    ownsA ownsB park (fun i hi=>(lease i hi).1)
  have inject (i j : Nat) (eq : B i=B j) : i=j := by
    change c.headB+Int.ofNat i=c.headB+Int.ofNat j at eq
    exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
  induction t with
  | zero =>
    refine ⟨fun _=>rfl,?_,fun _ _=>rfl,fun _ _=>rfl⟩
    intro i hi
    exact (Nat.not_lt_zero _ hi).elim
  | succ t ih =>
    have lt : t<n := by omega
    obtain ⟨leftHeld,cues,outside,grantHeld⟩:=ih lt.le
    have rawAt:=raw t lt.le
    have head : (R t).headB=B t := by
      have h : (R t).headB=c.headB+Int.ofNat (min t (n-1)) := rawAt.2.2.1
      rw [Nat.min_eq_left (by omega)] at h
      exact h
    let w:=(R t).tapeB (B t)
    let out:=texActualFirstReturnEnteringCuePutMaterial D hg mark w
    have stepTape : (R (t+1)).tapeB=overwrite (R t).tapeB (B t) out := by
      change (step T (R t)).tapeB=_
      unfold step
      change overwrite (R t).tapeB (R t).headB
        (texActualFirstReturnEnteringCuePutMaterial D hg mark ((R t).tapeB (R t).headB))=_
      rw [head]
    have fields:=texActualFirstReturnEnteringCuePutFieldsMaterial D hg mark w
    have rawHeld : stationarySlotOld (texEpochRecordGuidePos hg) w=
        stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B t)) := rawAt.2.2.2.2.1 (B t)
    refine ⟨?_,?_,?_,?_⟩
    · intro z
      rw [stepTape]
      by_cases same : z=B t
      · rw [same,overwrite,ite_eq_left rfl]
        exact fields.2.1.trans (leftHeld (B t))
      · rw [overwrite,ite_eq_right same]
        exact leftHeld z
    · intro i hi j
      rw [stepTape]
      by_cases now : i=t
      · subst i
        rw [overwrite,ite_eq_left rfl]
        exact (fields.1 j).trans (congrArg (fun u=>texActualFirstReturnEnteringCueBitsMaterial mark u j) rawHeld)
      · have other : B i≠B t := fun h=>now (inject i t h)
        rw [overwrite,ite_eq_right other]
        exact cues i (by omega) j
    · intro z off
      rw [stepTape,overwrite,ite_eq_right (off t (by omega))]
      exact outside z (fun i hi=>off i (by omega))
    · intro z no
      rw [stepTape]
      have off : z≠B t := by
        intro same
        rw [same] at no
        exact no (lease t lt).2
      rw [overwrite,ite_eq_right off]
      exact grantHeld z no

end TwoTapes.Physical.Preparation
