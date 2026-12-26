module
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual A-low rewind from the freshly painted finite slot. The
integer source corridor is derived from its measured indexed chart,
not an independently assigned marker. The entire B tape stays parked
at the actual short ruler endpoint. -/
theorem texActualFirstReturnAHomeFromPaintedLowMaterial {a b : Nat}
    (low : Fin a→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (A1 : Int) (n : Nat) (positive : 0<n)
    (atA : c.headA=A1+Int.ofNat (n-1))
    (chart : ∀ i<n,low (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (A1+Int.ofNat i)) (parked : ownsB c.headB) :
    ReadOnlyBankRun (texOriginalWritebackParkedALeftTable low) c n 1 A1 c.headB ownsA ownsB := by
  let high:=A1+Int.ofNat (n-1)
  have nonneg : (0:Int)≤Int.ofNat (n-1) := Int.ofNat_le.mpr (Nat.zero_le _)
  have left : A1≤c.headA := by rw [atA]; omega
  have right : c.headA≤high := by rw [atA]
  have address (z : Int) (lo : A1≤z) (hi : z≤high) :
      let i:=(z-A1).toNat
      i<n ∧ A1+Int.ofNat i=z := by
    intro i
    have cast : Int.ofNat i=z-A1 := Int.toNat_of_nonneg (by omega)
    have cap : Int.ofNat i≤Int.ofNat (n-1) := by
      rw [cast]
      change z≤A1+Int.ofNat (n-1) at hi
      simp only [Int.ofNat_eq_natCast] at hi ⊢
      omega
    exact ⟨Nat.lt_of_le_of_lt (Int.ofNat_le.mp cap) (Nat.sub_lt positive (by decide)),by rw [cast]; omega⟩
  have guide : ∀ z,A1≤z→z≤high→low (c.tapeA z)=decide (z=A1) := by
    intro z lo hi
    let i:=(z-A1).toNat
    obtain ⟨within,coord⟩:=address z lo hi
    have raw:=chart i within
    change low (c.tapeA (A1+Int.ofNat i))=decide (i=0) at raw
    rw [coord] at raw
    refine raw.trans (decide_eq_decide.mpr ?_)
    constructor
    · intro zero
      change A1+Int.ofNat i=z at coord
      rw [zero] at coord
      change A1+0=z at coord
      omega
    · intro home
      dsimp [i]
      rw [home]
      simp
  have lease : ∀ z,A1≤z → z≤high → ownsA z := by
    intro z lo hi
    obtain ⟨within,coord⟩:=address z lo hi
    rw [←coord]
    exact leaseA _ within
  have actual:=texOriginalWritebackActualParkedAHome low c entry A1 high left right guide ownsA ownsB parked lease
  have clock : (c.headA-A1).toNat+1=n := by
    have diff : c.headA-A1=Int.ofNat (n-1) := by rw [atA]; omega
    rw [diff,show (Int.ofNat (n-1)).toNat=n-1 from Int.toNat_natCast (n-1)]
    omega
  rw [clock] at actual
  exact actual

end TwoTapes.Physical.Preparation
