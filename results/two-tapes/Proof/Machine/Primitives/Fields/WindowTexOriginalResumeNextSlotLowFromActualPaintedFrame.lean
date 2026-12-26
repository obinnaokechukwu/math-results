module
public import WindowTexOriginalResumeActualNextSlotLow
public import WindowTexFixedBFrameSlotsActualRuntimePaintedGuides
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Extract the actual first next A slot-low from the original completed
whole allocation. The child and reset may change payload words but
must have preserved this decoded guide. No runtime final bit is inferred. -/
theorem texOriginalResumeNextSlotLowFromActualPaintedFrame
    {q a b : Nat} (K m N j : Nat) (width : 0<K*m) (more : j+1<N)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed N allocated)
    (low : Fin a → Bool)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (reached : Configuration 3 a b) (entry : reached.state=0)
    (atCurrent : reached.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (reached.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB : Int → Prop)
    (wholeLease : ∀ i<N,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (parked : ownsB reached.headB) :
    ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low) reached (1+K*m) 2
      (allocatedSeed.headA+Int.ofNat ((j+1)*(K*m))) reached.headB ownsA ownsB := by
  let w := K*m
  have addr (i : Nat) : reached.headA+Int.ofNat i=allocatedSeed.headA+Int.ofNat (j*w+i) := by
    have cast : Int.ofNat (j*w+i)=Int.ofNat (j*w)+Int.ofNat i := (Int.ofNat_add_ofNat (j*w) i).symm
    rw [atCurrent,cast,Int.add_assoc]
  have next : reached.headA+Int.ofNat w=allocatedSeed.headA+Int.ofNat ((j+1)*w) := by
    rw [addr,Nat.succ_mul]
  have guide (i : Nat) (seen : i<N) (t : Nat) (inside : t<w) :
      low (reached.tapeA (allocatedSeed.headA+Int.ofNat (i*w+t)))=decide (t=0) := by
    let z := allocatedSeed.headA+Int.ofNat (i*w+t)
    have h := guides i seen t inside
    change allocated.tapeA z=(if i=0 then putFirst else putLater) (allocatedSeed.tapeA z)
      (decide (t=0)) (decide (t+1=w)) at h
    rw [guideHeld,h]
    by_cases first : i=0
    · rw [ite_eq_left first]
      exact readFirst _ _ _
    · rw [ite_eq_right first]
      exact readLater _ _ _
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
