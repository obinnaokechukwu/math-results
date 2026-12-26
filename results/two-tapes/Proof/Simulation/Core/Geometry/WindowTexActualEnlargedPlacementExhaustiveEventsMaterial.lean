module
public import WindowTexActualEnlargedPlacementLocalGuideRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact mode/address partition. The only selected output rows
are the actual forward halves of the short pairs; neither reverse
halves, earlier width rows, nor later deposit/allocator rows can
write the local guide. The clocks are inputs describing the same
measured run, not a prescribed tape or reachability assumption. -/
theorem texActualEnlargedPlacementExhaustiveEventsMaterial {q a b : Nat}
    (R : Nat→Configuration q a b) (blocks m start paid : Nat)
    (mp : 0<m) (W : Int) :
    let base:=146+18
    let stop:=start+(blocks+1)*(m+m)
    let nextBank:=base+4*(blocks+1)
    (∀ t≤start,(R t).state.val<base ∨ nextBank≤(R t).state.val) →
    (∀ j≤blocks,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headB=W+Int.ofNat (j*m+i) ∧
      (R (t+1)).state.val=base+4*j+(if i+1=m then 1 else 0)) →
    (∀ j≤blocks,∀ i<m,let v:=(R (start+j*(m+m)+m+i+1)).state.val
      base+4*j+2≤v ∧ v≤base+4*j+3) →
    (∀ t,stop<t→t≤paid→nextBank≤(R t).state.val) →
    ∀ t<paid,∀ j,texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state=some j →
      ∃ i,i<m ∧ t=start+j*(m+m)+i ∧ (R t).headB=W+Int.ofNat (j*m+i) := by
  intro base stop nextBank before forward reverseRows after t ht j sel
  obtain ⟨hj,mode⟩:=texActualEnlargedPlacementProducedBlockExactMaterial 146 blocks j (R (t+1)).state sel
  have tStart : start≤t := by
    by_contra h
    rcases before (t+1) (by omega) with hlow|hhigh
    · rcases mode with eq|eq <;> dsimp [base] at * <;> omega
    · rcases mode with eq|eq <;> dsimp [nextBank,base] at * <;> omega
  have tStop : t<stop := by
    by_contra h
    have large:=after (t+1) (by omega) (by omega)
    rcases mode with eq|eq <;> dsimp [nextBank,base] at * <;> omega
  let v:=t-start
  let d:=m+m
  let l:=v/d
  let r:=v%d
  have dp : 0<d := by dsimp [d]; omega
  have splitTime : l*d+r=v := by
    dsimp [l,r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod v d
  have remLt : r<d := Nat.mod_lt _ dp
  have vLt : v<(blocks+1)*d := by dsimp [v,d,stop] at *; omega
  have hl : l≤blocks := by
    by_contra bad
    have h:=Nat.mul_le_mul_right d (show blocks+1≤l by omega)
    omega
  have tick : t=start+l*(m+m)+r := by dsimp [v,d] at splitTime; omega
  by_cases low : r<m
  · obtain ⟨head,st⟩:=forward l hl r low
    have matchState : (R (t+1)).state.val=base+4*l+(if r+1=m then 1 else 0) := by
      rw [tick]
      exact st
    have equal : j=l := by
      by_cases last : r+1=m
      · rw [ite_eq_left last] at matchState
        rcases mode with eq|eq <;> dsimp [base] at * <;> omega
      · rw [ite_eq_right last] at matchState
        rcases mode with eq|eq <;> dsimp [base] at * <;> omega
    refine ⟨r,low,?_,?_⟩
    · rw [equal]; exact tick
    · rw [equal,tick]; exact head
  · let i:=r-m
    have hi : i<m := by dsimp [i,d] at *; omega
    have date : t+1=start+l*(m+m)+m+i+1 := by dsimp [i]; omega
    have h:=reverseRows l hl i hi
    rw [←date] at h
    rcases mode with eq|eq <;> dsimp [base] at * <;> omega

end TwoTapes.Physical.Preparation
