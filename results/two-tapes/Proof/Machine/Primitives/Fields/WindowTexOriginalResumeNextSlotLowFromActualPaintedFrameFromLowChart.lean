module
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrame
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texOriginalResumeNextSlotLowFromActualPaintedFrameFromLowChart
    {q a b : Nat} (K m N j : Nat) (width : 0<K*m) (more : j+1<N)
    (allocatedBase : Int) (allocated : Configuration q a b)
    (low : Fin a → Bool)
    (paintedLow : ∀ i<N,∀ t<K*m,low (allocated.tapeA (allocatedBase+Int.ofNat (i*(K*m)+t)))=decide (t=0))
    (reached : Configuration 3 a b) (entry : reached.state=0)
    (atCurrent : reached.headA=allocatedBase+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB : Int → Prop)
    (wholeLease : ∀ i<N,∀ t<K*m,ownsA (allocatedBase+Int.ofNat (i*(K*m)+t)))
    (parked : ownsB reached.headB) :
    ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low) reached (1+K*m) 2
      (allocatedBase+Int.ofNat ((j+1)*(K*m))) reached.headB ownsA ownsB := by
  let w := K*m
  have addr (i : Nat) : reached.headA+Int.ofNat i=allocatedBase+Int.ofNat (j*w+i) := by
    have cast : Int.ofNat (j*w+i)=Int.ofNat (j*w)+Int.ofNat i := (Int.ofNat_add_ofNat (j*w) i).symm
    rw [atCurrent,cast,Int.add_assoc]
  have next : reached.headA+Int.ofNat w=allocatedBase+Int.ofNat ((j+1)*w) := by
    rw [addr,Nat.succ_mul]
  have guide (i : Nat) (seen : i<N) (t : Nat) (inside : t<w) :
      low (reached.tapeA (allocatedBase+Int.ofNat (i*w+t)))=decide (t=0) := by
    rw [guideHeld]
    exact paintedLow i seen t inside
  have chart (i : Nat) (inside : i<w) :
      low (reached.tapeA (reached.headA+Int.ofNat (i+1)))=decide (i+1=w) := by
    by_cases endHere : i+1=w
    · rw [endHere,next]
      have h := guide (j+1) more 0 width
      simpa only [Nat.add_zero] using h
    · rw [addr,decide_eq_false endHere]
      exact (guide j (by omega) (i+1) (by omega)).trans (decide_eq_false (by omega))
  have owns (i : Nat) (inside : i<w) : ownsA (reached.headA+Int.ofNat (i+1)) := by
    by_cases endHere : i+1=w
    · rw [endHere,next]
      simpa only [Nat.add_zero] using wholeLease (j+1) more 0 width
    · rw [addr]
      exact wholeLease j (by omega) (i+1) (by omega)
  have startOwn : ownsA reached.headA := by
    rw [atCurrent]
    simpa only [Nat.add_zero] using wholeLease j (by omega) 0 width
  have paid := texOriginalResumeActualNextSlotLow low reached entry w width chart ownsA ownsB
    startOwn parked owns
  rw [next] at paid
  exact paid

end TwoTapes.Physical.Preparation
