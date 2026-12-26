module
public import WindowTexActualR6EnlargedCleanGuidedStartupIndexedChartMaterial
public import WindowTexActualEnlargedPlacementExhaustiveEventsMaterial
public import WindowTexActualMirrorEventsOfMeasuredDepositModesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual new fixed guide chart from two true measured mode
chronologies of the literal old raw-projected outer execution.
The exact physical placement clock ends at actual deposit
start, and the subsequent physical deposit cannot reauthor
any earlier W cell. No additional ticks or incoming guide
freshness are used. -/
theorem texActualR6EnlargedCleanGuidedStartupChartFromModesMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b))
    (W : Int) (m start paid : Nat) (mp : 0<m)
    (done : start+(blocks+1)*(m+m)+m≤paid) :
    let base:=146+18
    let dep:=texActualSelectedMirrorDepositBase blocks
    let cut:=start+(blocks+1)*(m+m)
    let B0:=W+Int.ofNat ((blocks+1)*m-1)
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let R:=run T seed
    (∀ t≤start,(old t).state.val<base ∨ dep+4≤(old t).state.val) →
    (∀ j≤blocks,∀ i<m,let t:=start+j*(m+m)+i
      (old t).headB=W+Int.ofNat (j*m+i) ∧
      shortLow ((old t).tapeA ((old t).headA))=decide (i=0) ∧
      (old (t+1)).state.val=base+4*j+(if i+1=m then 1 else 0)) →
    (∀ j≤blocks,∀ i<m,let v:=(old (start+j*(m+m)+m+i+1)).state.val
      base+4*j+2≤v ∧ v≤base+4*j+3) →
    (∀ t≤cut,(old t).state.val<dep ∨
      (dep+4≤(old t).state.val ∧ (old t).state.val<dep+13)) →
    (∀ i<m,(old (cut+i)).headB=B0+Int.ofNat i ∧
      (old (cut+i+1)).state.val=(if i+1=m then dep+1 else dep)) →
    (∀ t,cut+m<t→t≤paid→
      (dep+2≤(old t).state.val ∧ (old t).state.val<dep+4) ∨ dep+13≤(old t).state.val) →
    ∀ j≤blocks,∀ i<m,j*m+i<(blocks+1)*m-1 →
      let z:=W+Int.ofNat (j*m+i)
      texEpochRecordLeftRead hg ((R paid).tapeB z)=decide (j=0 ∧ i=0) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R paid).tapeB z) l=decide (l=Fin.last k ∧ j=6 ∧ i=0)) ∧
      texEpochMirrorHighMarker D hg ((R paid).tapeB z)=false := by
  intro base dep cut B0 old T R before produced reverseRows beforeDeposit scan afterDeposit
  have state (t : Nat) : (R t).state=(old t).state :=
    (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.1
  have head (t : Nat) : (R t).headB=(old t).headB :=
    (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.2.2.2.1
  have aFields (t : Nat) : (R t).tapeA=(old t).tapeA ∧ (R t).headA=(old t).headA :=
    ⟨(texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.2.1,
      (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.2.2.1⟩
  have depEq : dep=base+4*(blocks+1) := by
    unfold dep base texActualSelectedMirrorDepositBase
    omega
  have afterCut (t : Nat) (late : cut<t) (within : t≤paid) : dep≤(old t).state.val := by
    by_cases early : t≤cut+m
    · let i:=t-cut-1
      have hi : i<m := by dsimp [i]; omega
      have date : cut+i+1=t := by dsimp [i]; omega
      have st:=(scan i hi).2
      rw [date] at st
      split at st <;> omega
    · rcases afterDeposit t (by omega) within with rew|append <;> omega
  have exhaustive:=texActualEnlargedPlacementExhaustiveEventsMaterial old blocks m start paid mp W
    (by
      intro t ht
      rcases before t ht with low|high
      · exact Or.inl low
      · right
        rw [←depEq]
        omega)
    (by intro j hj i hi; exact ⟨(produced j hj i hi).1,(produced j hj i hi).2.2⟩)
    reverseRows (by intro t ht within; rw [←depEq]; exact afterCut t ht within)
  have beforeMode (t : Nat) (ht : t≤cut) : (old t).state.val<dep ∨ dep+2≤(old t).state.val := by
    rcases beforeDeposit t ht with low|high
    · exact Or.inl low
    · exact Or.inr (by omega)
  have afterMode (t : Nat) (ht : cut+m<t) (within : t≤paid) : dep+2≤(old t).state.val := by
    rcases afterDeposit t ht within with rew|append <;> omega
  have events:=texActualMirrorEventsOfMeasuredDepositModesMaterial
    (texActualSelectedOuterStartupTable hg raw) seed dep cut m paid B0 done beforeMode scan afterMode
  refine texActualR6EnlargedCleanGuidedStartupIndexedChartMaterial D hg blocks raw shortLow seed
    W m paid start mp (by dsimp [cut] at *; omega) ?_ ?_ ?_
  · intro j hj i hi t
    obtain ⟨atB,low,mode⟩:=produced j hj i hi
    refine ⟨(head t).trans atB,?_,?_⟩
    · rw [(aFields t).1,(aFields t).2]
      exact low
    · rw [state (t+1)]
      apply texActualEnlargedPlacementProducedBlockAtMaterial 146 blocks j _ hj
      by_cases last : i+1=m
      · right
        rw [ite_eq_left last] at mode
        exact mode
      · left
        rw [ite_eq_right last] at mode
        simpa only [Nat.add_zero] using mode
  · intro t ht j hit
    rw [state (t+1)] at hit
    obtain ⟨i,hi,date,atB⟩:=exhaustive t ht j hit
    exact ⟨i,hi,date,(head t).trans atB⟩
  · intro t within hit
    rw [state t,state (t+1)] at hit
    have late : cut≤t := by
      by_contra tooEarly
      have h:=events.1 t (by omega)
      exact Bool.noConfusion (h.symm.trans hit)
    have early : t<cut+m := by
      by_contra tooLate
      have h:=events.2.2 t (by omega) within
      exact Bool.noConfusion (h.symm.trans hit)
    let i:=t-cut
    have hi : i<m := by dsimp [i]; omega
    have date : cut+i=t := by dsimp [i]; omega
    have atB:=(scan i hi).1
    rw [date] at atB
    rw [head t,atB]
    exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))

end TwoTapes.Physical.Preparation
