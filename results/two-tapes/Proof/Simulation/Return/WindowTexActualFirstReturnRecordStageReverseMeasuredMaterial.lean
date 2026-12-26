module
public import WindowTexFixedKSlotNavigationMeasuredPassAndGuide
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Both heads rewind from the actual last copied record along the
fresh selected slot-low guide. B does not inspect a stale guide in
the child arena; it moves once per real A stroke and parks on the
last low cell. The length n can be 4m+1 inside a larger Km slot. -/
theorem texActualFirstReturnRecordStageReverseMeasuredMaterial {a b : Nat}
    (lowA : Fin a→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (A1 B1 : Int) (n : Nat) (positive : 0<n)
    (atA : c.headA=A1+Int.ofNat (n-1)) (atB : c.headB=B1+Int.ofNat (n-1))
    (chart : ∀ i<n,lowA (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (B1+Int.ofNat i)) :
    ReadOnlyBankRun (signedRulerDriveTable lowA .left .left false) c n 1 A1 B1 ownsA ownsB := by
  have aa (i : Nat) (hi : i<n) : signedRulerAddress c.headA .left i=A1+Int.ofNat (n-1-i) := by
    rw [atA]
    exact texSlotKNavLeftAddress A1 n i hi
  have bb (i : Nat) (hi : i<n) : signedRulerAddress c.headB .left i=B1+Int.ofNat (n-1-i) := by
    rw [atB]
    exact texSlotKNavLeftAddress B1 n i hi
  have guide (i : Nat) (hi : i<n) :
      lowA (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=n) := by
    rw [aa i hi,chart (n-1-i) (by omega)]
    apply decide_eq_decide.mpr
    omega
  have ownA (i : Nat) (hi : i<n) : ownsA (signedRulerAddress c.headA .left i) := by
    rw [aa i hi]
    exact leaseA (n-1-i) (by omega)
  have ownB (i : Nat) (hi : i≤(if false then n else n-1)) :
      ownsB (signedRulerAddress c.headB .left i) := by
    have within : i<n := by simp only [Bool.false_eq_true,ite_false] at hi; omega
    rw [bb i within]
    exact leaseB (n-1-i) (by omega)
  obtain ⟨early,done,visits⟩:=signedRulerDriveRun lowA .left .left false c n positive entry
    guide ownsA ownsB ownA ownB
  refine ⟨?_,?_,visits⟩
  · intro t ht
    rw [early t ht]
    change (0:Fin 2)≠1
    decide
  · have last : n-1<n := Nat.sub_lt positive (by decide)
    rw [done,aa (n-1) last]
    change (⟨1,c.tapeA,c.tapeB,A1+Int.ofNat (n-1-(n-1)),signedRulerAddress c.headB .left (n-1)⟩ : Configuration 2 a b)=_
    rw [bb (n-1) last]
    simp only [Nat.sub_self,Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]

end TwoTapes.Physical.Preparation
