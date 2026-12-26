module
public import WindowTexActualR6EnlargedCleanGuidedStartupPaidStepFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- True short placement bands are disjoint, including
m=1. Exact addressed forward-row event cannot be a second
different (block,offset) event at the same cell. -/
theorem texActualEnlargedPlacementAddressInjectiveMaterial (W : Int) (m j i j' i' : Nat)
    (hi : i<m) (hi' : i'<m)
    (h : W+Int.ofNat (j*m+i)=W+Int.ofNat (j'*m+i')) :
    j=j' ∧ i=i' := by
  have eq : j*m+i=j'*m+i' := Int.ofNat_inj.mp (Int.add_left_cancel h)
  have same : j=j' := by
    by_contra bad
    rcases Nat.lt_or_gt_of_ne bad with lt|gt
    · have bound:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at bound
      omega
    · have bound:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at bound
      omega
  subst j'
  exact ⟨rfl,by omega⟩

/-- Actual indexed W-guide chart on the same fixed new
startup run. The exact paid producer chronology is an
explicit input to this pure transport lemma (to be bound
to the actual enlarged raw first-hit chain); it contains
no prescribed endpoint tape. Each genuine forward event
authors the selected address once. Later non-deposit rows
preserve the resulting clean field, and a second selected
forward event at that address is physically impossible.
B0 and the true separate deposit are excluded here. -/
theorem texActualR6EnlargedCleanGuidedStartupIndexedChartMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b))
    (W : Int) (m paid start : Nat) (mp : 0<m) (done : start+(blocks+1)*(m+m)≤paid) :
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let R:=run T seed
    let B0:=W+Int.ofNat ((blocks+1)*m-1)
    (∀ j≤blocks,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headB=W+Int.ofNat (j*m+i) ∧
      shortLow ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state=some j) →
    (∀ t<paid,∀ j,texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state=some j →
      ∃ i,i<m ∧ t=start+j*(m+m)+i ∧ (R t).headB=W+Int.ofNat (j*m+i)) →
    (∀ t<paid,texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) (R t).state (R (t+1)).state=true →
      B0≤(R t).headB) →
    ∀ j≤blocks,∀ i<m,j*m+i<(blocks+1)*m-1 →
      let z:=W+Int.ofNat (j*m+i)
      texEpochRecordLeftRead hg ((R paid).tapeB z)=decide (j=0 ∧ i=0) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R paid).tapeB z) l=decide (l=Fin.last k ∧ j=6 ∧ i=0)) ∧
      texEpochMirrorHighMarker D hg ((R paid).tapeB z)=false := by
  intro T R B0 forward exhaustive deposit j hj i hi below z
  let author:=start+j*(m+m)+i
  have span : j*(m+m)+(m+m)≤(blocks+1)*(m+m) := by
    have h:=Nat.mul_le_mul_right (m+m) (Nat.succ_le_succ hj)
    rw [Nat.succ_mul] at h
    exact h
  have paidRoom : author+1≤paid := by dsimp [author]; omega
  have addr : (R author).headB=z := (forward j hj i hi).1
  have atLow : shortLow ((R author).tapeA ((R author).headA))=decide (i=0) := (forward j hj i hi).2.1
  have block : texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (author+1)).state=some j := (forward j hj i hi).2.2
  have localRoom : z<B0 := by
    change W+Int.ofNat (j*m+i)<W+Int.ofNat ((blocks+1)*m-1)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr below) W
  let Good (t : Nat) : Prop :=
    texEpochRecordLeftRead hg ((R t).tapeB z)=decide (j=0 ∧ i=0) ∧
    (∀ l,texEpochLaneGuideRead D hg ((R t).tapeB z) l=decide (l=Fin.last k ∧ j=6 ∧ i=0)) ∧
    texEpochMirrorHighMarker D hg ((R t).tapeB z)=false
  have stepFields (t : Nat) := texActualR6EnlargedCleanGuidedStartupPaidStepFieldsMaterial D hg blocks raw shortLow (R t)
  have written : Good (author+1) := by
    have fields:=(stepFields author).1 j block
    change texEpochRecordLeftRead hg ((R (author+1)).tapeB ((R author).headB))=
        (decide (j=0)&&shortLow ((R author).tapeA ((R author).headA))) ∧
      (∀ l : Fin (k+1),texEpochLaneGuideRead D hg ((R (author+1)).tapeB ((R author).headB)) l=
        (decide (l=Fin.last k)&&(decide (j=6)&&shortLow ((R author).tapeA ((R author).headA))))) ∧
      texEpochMirrorHighMarker D hg ((R (author+1)).tapeB ((R author).headB))=false at fields
    rw [atLow,addr] at fields
    unfold Good
    exact ⟨fields.1.trans (by simp),fun l=>(fields.2.1 l).trans (by simp),fields.2.2⟩
  have preserve (t : Nat) (late : author+1≤t) (within : t<paid) (old : Good t) : Good (t+1) := by
    unfold Good at old ⊢
    by_cases seen : z=(R t).headB
    · have blockNone : texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state=none := by
        cases h : texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state with
        | none => rfl
        | some j' =>
          obtain ⟨i',hi',when,phys⟩:=exhaustive t within j' h
          have coord : W+Int.ofNat (j*m+i)=W+Int.ofNat (j'*m+i') := seen.trans phys
          obtain ⟨sameJ,sameI⟩:=texActualEnlargedPlacementAddressInjectiveMaterial W m j i j' i' hi hi' coord
          rw [←sameJ,←sameI] at when
          have impossible : t=author := when
          omega
      have notDeposit : texActualSelectedMirrorDepositOutput (texActualSelectedMirrorDepositBase blocks) (R t).state (R (t+1)).state=false := by
        apply Bool.eq_false_of_not_eq_true
        intro hit
        have h:=deposit t within hit
        rw [←seen] at h
        omega
      have fresh : texEpochMirrorHighMarker D hg ((R t).tapeB ((R t).headB))=false := by rw [←seen]; exact old.2.2
      have fields:=(stepFields t).2.1 blockNone notDeposit fresh
      change stationarySlotPayload (texEpochRecordGuidePos hg) ((R (t+1)).tapeB ((R t).headB))=
        stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB ((R t).headB)) ∧
        texEpochRecordLeftRead hg ((R (t+1)).tapeB ((R t).headB))=texEpochRecordLeftRead hg ((R t).tapeB ((R t).headB)) ∧
        ∀ l,texEpochLaneGuideRead D hg ((R (t+1)).tapeB ((R t).headB)) l=texEpochLaneGuideRead D hg ((R t).tapeB ((R t).headB)) l at fields
      rw [←seen] at fields
      refine ⟨fields.2.1.trans old.1,fun l=>(fields.2.2 l).trans (old.2.1 l),?_⟩
      unfold texEpochMirrorHighMarker
      rw [fields.2.1,fields.2.2]
      exact old.2.2
    · have held : (R (t+1)).tapeB z=(R t).tapeB z := (stepFields t).2.2 z seen
      rw [held]
      exact old
  have all (t : Nat) (bounded : author+1+t≤paid) : Good (author+1+t) := by
    induction t with
    | zero => exact written
    | succ t ih =>
      have h:=preserve (author+1+t) (by omega) (by omega) (ih (by omega))
      exact h
  have final : author+1+(paid-(author+1))=paid := by omega
  have proof:=all (paid-(author+1)) (by omega)
  rw [final] at proof
  exact proof

end TwoTapes.Physical.Preparation
