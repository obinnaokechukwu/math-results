module
public import WindowTexActualRestoredMarkSourceMaterial
public import WindowTexStationarySourceLeftEveryPaidVisit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Locate the true restored stationary mark and then perform the
literal two reflected short strokes. The actual first producing
stop is center+1+4m; B is center-2m from the initial D. -/
theorem texActualRestoredMarkFindsDirectSourceLeft {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool)
    (c : Configuration 6 a b) (center m : Nat) (positive : 0<m)
    (entry : c.state=5) (left : 2*m≤center)
    (chart : ∀ i≤center,marked (c.tapeB (c.headB+Int.ofNat i))=decide (i=center))
    (lowChart : ∀ i<m,shortLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<m,shortHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) :
    let R:=run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c
    let paid:=center+1+4*m
    (∀ t<paid,(R t).state≠4) ∧
    R paid=⟨4,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (center-2*m)⟩ := by
  intro R paid
  let T:=texActualRestoredMarkSourceTable marked shortLow shortHigh
  let mid : Configuration 5 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat center⟩
  have seek := texActualRestoredMarkSeekMeasured marked shortLow shortHigh c center entry chart
  have arrived : R (center+1)=texActualRestoredMarkSourceEmbed mid := by
    have exactPose := seek (center+1) le_rfl
    change R (center+1)=_ at exactPose
    rw [ite_eq_left rfl,Nat.min_eq_right (by omega)] at exactPose
    exact exactPose
  have addRun (x : Configuration 6 a b) (j t : Nat) :
      run T x (j+t)=run T (run T x j) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change step T (run T x (j+t))=step T (run T (run T x j) t)
      rw [ih]
  have after (t : Nat) : R (center+1+t)=
      texActualRestoredMarkSourceEmbed (run (texStationarySourceLeftTable shortLow shortHigh) mid t) := by
    change run T c (center+1+t)=_
    rw [addRun]
    have atMid : run T c (center+1)=texActualRestoredMarkSourceEmbed mid := arrived
    rw [atMid]
    exact texActualRestoredMarkSourceReplay marked shortLow shortHigh mid t
  have measured := texStationarySourceLeftMeasured shortLow shortHigh mid m positive rfl lowChart highChart
  constructor
  · intro t ht bad
    by_cases early : t<center+1
    · have exactPose := seek t (Nat.le_of_lt early)
      change R t=_ at exactPose
      rw [exactPose,ite_eq_right (Nat.ne_of_lt early)] at bad
      exact (by decide : (5:Fin 6)≠4) bad
    · let j:=t-(center+1)
      have clock : center+1+j=t := by dsimp [j]; omega
      have cap : j<4*m := by dsimp [j,paid] at *; omega
      rw [←clock,after] at bad
      apply measured.1 j cap
      apply Fin.ext
      have value := congrArg (fun q : Fin 6=>q.val) bad
      change (run (texStationarySourceLeftTable shortLow shortHigh) mid j).state.val=4 at value
      exact value
  · change R (center+1+4*m)=_
    rw [after,measured.2]
    have exactB : c.headB+Int.ofNat center-Int.ofNat (2*m)=c.headB+Int.ofNat (center-2*m) := by
      have cast : Int.ofNat (center-2*m)=Int.ofNat center-Int.ofNat (2*m) :=
        Int.natCast_sub left
      rw [cast]
      omega
    change (⟨4,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat center-Int.ofNat (2*m)⟩ : Configuration 6 a b)=_
    rw [exactB]

end TwoTapes.Physical.Preparation
