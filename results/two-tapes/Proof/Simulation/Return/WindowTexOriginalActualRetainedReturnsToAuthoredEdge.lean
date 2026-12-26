module
public import WindowTexOriginalActualRetainedParkedBReverse
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualRetainedLeaveLocalWLeft {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

/-- Park the already staged retained record at its real A home.
First read the local W-left guide, pay the actual one-cell crossing
into stationary high, then seek the independently authored final
stationary edge. The two selectors are distinct and examined only
on their respective actual disjoint address intervals. -/
theorem texOriginalActualRetainedReturnsToAuthoredEdge {a b : Nat}
    (windowLeft edgeMark : Fin b→Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (W stationHigh edge : Int) (adjacent : W=stationHigh+1)
    (localRange : W≤c.headB) (edgeRange : edge≤stationHigh)
    (localChart : ∀ z,W≤z→z≤c.headB→windowLeft (c.tapeB z)=decide (z=W))
    (stationChart : ∀ z,edge≤z→z≤stationHigh→edgeMark (c.tapeB z)=decide (z=edge))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,edge≤z→z≤c.headB → ownsB z) :
    let first := taggedSeekTable .b .reverse (fun _ : Fin a=>false) windowLeft
    let cross := texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=b)
    let last := taggedSeekTable .b .reverse (fun _ : Fin a=>false) edgeMark
    let mid := phaseSpliceTable first cross (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable mid last (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let d := (c.headB-W).toNat+1
    let f := (stationHigh-edge).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) (d+1+f)
      (phaseSpliceNewMode 4 (1:Fin 2)) c.headA edge ownsA ownsB := by
  intro first cross last mid T d f
  have readW := texOriginalActualRetainedParkedBReverse windowLeft c entry W localRange localChart ownsA ownsB park
    (fun z lo hi=>lease z (by omega) hi)
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,W⟩
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have crosses : run cross x 1=⟨1,c.tapeA,c.tapeB,c.headA,stationHigh⟩ := by
    change step cross x=_
    unfold step
    dsimp only [cross,x,texOriginalActualRetainedLeaveLocalWLeft]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    have pose : W+(-1)=stationHigh := by omega
    rw [pose]
  have readCross : ReadOnlyBankRun cross x 1 1 c.headA stationHigh ownsA ownsB := by
    refine ⟨?_,crosses,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact ⟨park,lease W (by omega) localRange⟩
      · rw [crosses]
        exact ⟨park,lease stationHigh edgeRange (by omega)⟩
  have firstTwo := readOnlyBankAppend first cross c d 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    c.headA W c.headA stationHigh ownsA ownsB readW readCross (by decide)
  let z : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,stationHigh⟩
  have readEdge := texOriginalActualRetainedParkedBReverse edgeMark z rfl edge edgeRange stationChart ownsA ownsB park
    (fun v lo hi=>by
      have hi' : v≤stationHigh := hi
      exact lease v lo (by omega))
  exact readOnlyBankAppend mid last (phaseSpliceOldCfg 2 c) (d+1) f
    (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2) (1:Fin 2) c.headA stationHigh c.headA edge ownsA ownsB
    firstTwo readEdge (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
