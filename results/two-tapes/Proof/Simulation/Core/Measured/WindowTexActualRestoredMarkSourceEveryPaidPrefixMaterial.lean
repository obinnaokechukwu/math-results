module
public import WindowTexActualRestoredMarkSourceMaterial
public import WindowTexStationarySourceLeftEveryPaidVisit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every genuine paid restored-mark scan and four short stroke lies in the actual source corridor; the entire B tape is read only. -/
theorem texActualRestoredMarkSourceEveryPaidPrefixMaterial {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool)
    (c : Configuration 6 a b) (center m : Nat) (positive : 0<m)
    (entry : c.state=5) (left : 2*m≤center)
    (chart : ∀ i≤center,marked (c.tapeB (c.headB+Int.ofNat i))=decide (i=center))
    (lowChart : ∀ i<m,shortLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<m,shortHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) :
    let R:=run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c
    let paid:=center+1+4*m
    ∀ t≤paid,(R t).tapeB=c.tapeB ∧
      c.headA≤(R t).headA ∧ (R t).headA≤c.headA+Int.ofNat (m-1) ∧
      c.headB≤(R t).headB ∧ (R t).headB≤c.headB+Int.ofNat center := by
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
  have visits := texStationarySourceLeftEveryPaidVisit shortLow shortHigh mid m positive rfl lowChart highChart
  intro t cap
  by_cases early : t≤center+1
  · have atT := seek t early
    change R t=_ at atT
    rw [atT]
    have nn : (0:Int)≤Int.ofNat (m-1) := Int.natCast_nonneg _
    have bnn : (0:Int)≤Int.ofNat (min t center) := Int.natCast_nonneg _
    have bcap : Int.ofNat (min t center)≤Int.ofNat center := Int.ofNat_le.mpr (Nat.min_le_right _ _)
    change c.tapeB=c.tapeB ∧ c.headA≤c.headA ∧ c.headA≤c.headA+Int.ofNat (m-1) ∧
      c.headB≤c.headB+Int.ofNat (min t center) ∧ c.headB+Int.ofNat (min t center)≤c.headB+Int.ofNat center
    exact ⟨rfl,le_rfl,by omega,by omega,by omega⟩
  · let j:=t-(center+1)
    have clock : center+1+j=t := by dsimp [j]; omega
    have jcap : j≤4*m := by dsimp [paid,j] at *; omega
    have atT : R t=texActualRestoredMarkSourceEmbed
        (run (texStationarySourceLeftTable shortLow shortHigh) mid j) := by
      rw [←clock,after]
    rw [atT]
    obtain ⟨aLo,aHi,bLo,bHi,_,bSame⟩ := visits j jcap
    let x:=run (texStationarySourceLeftTable shortLow shortHigh) mid j
    change x.tapeB=c.tapeB ∧ c.headA≤x.headA ∧ x.headA≤c.headA+Int.ofNat (m-1) ∧
      c.headB≤x.headB ∧ x.headB≤c.headB+Int.ofNat center
    change c.headB+Int.ofNat center-Int.ofNat (2*m)≤x.headB at bLo
    have ll : Int.ofNat (2*m)≤Int.ofNat center := Int.ofNat_le.mpr left
    exact ⟨bSame,aLo,aHi,by omega,bHi⟩

end TwoTapes.Physical.Preparation
