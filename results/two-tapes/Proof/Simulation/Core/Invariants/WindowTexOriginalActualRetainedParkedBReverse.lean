module
public import WindowGeneralTaggedSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured B-only reverse seek to a genuine unique guide, while
A holds the actual staged retained record. All raw words echo.
This is used only on the known interval between the physical
starting head and the separately authored target. -/
theorem texOriginalActualRetainedParkedBReverse {a b : Nat}
    (mark : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0) (target : Int)
    (fromLe : target≤c.headB)
    (chart : ∀ z,target≤z→z≤c.headB→mark (c.tapeB z)=decide (z=target))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,target≤z→z≤c.headB → ownsB z) :
    let T := taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark
    let paid := (c.headB-target).toNat+1
    ReadOnlyBankRun T c paid 1 c.headA target ownsA ownsB := by
  intro T paid
  have cast : Int.ofNat (c.headB-target).toNat=c.headB-target := Int.toNat_of_nonneg (by omega)
  have coord (i : Nat) : SeekSide.b.bColumn .reverse c.headB i=c.headB-Int.ofNat i := rfl
  have points (i : Nat) (hi : i<paid) : target≤SeekSide.b.bColumn .reverse c.headB i ∧
      SeekSide.b.bColumn .reverse c.headB i≤c.headB := by
    rw [coord]
    have bound : Int.ofNat i≤Int.ofNat (c.headB-target).toNat := Int.ofNat_le.mpr (by dsimp [paid] at hi; omega)
    rw [cast] at bound
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have sees (i : Nat) (hi : i<paid) :
      seekSees .b (fun _ : Fin a=>false) mark
        (c.tapeA (SeekSide.b.aColumn .reverse c.headA i))
        (c.tapeB (SeekSide.b.bColumn .reverse c.headB i))=decide (i+1=paid) := by
    change mark (c.tapeB (SeekSide.b.bColumn .reverse c.headB i))=_
    rw [chart _ (points i hi).1 (points i hi).2]
    have eq : (SeekSide.b.bColumn .reverse c.headB i=target)↔(i+1=paid) := by
      rw [coord]
      dsimp [paid]
      omega
    exact decide_eq_decide.mpr eq
  obtain ⟨trace,earlier,hit⟩ := runTaggedSeek .b .reverse (fun _ : Fin a=>false) mark c paid (Nat.succ_pos _) entry
    sees ownsA ownsB (fun _ _=>park) (fun i hi=>lease _ (points i hi).1 (points i hi).2)
  have endpoint : run T c paid=⟨1,c.tapeA,c.tapeB,c.headA,target⟩ := by
    have h := trace paid le_rfl
    have bHead : (run T c paid).headB=SeekSide.b.bColumn .reverse c.headB (min paid (paid-1)) := h.2.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),coord,show paid-1=(c.headB-target).toNat from rfl,cast] at bHead
    have bHome : (run T c paid).headB=target := by omega
    have aHome : (run T c paid).headA=c.headA := h.2.1
    let z := run T c paid
    have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    change z=_
    rw [eta,hit,h.2.2.2.1,h.2.2.2.2.1,aHome,bHome]
  refine ⟨fun t ht=>by rw [earlier t ht]; decide,endpoint,?_⟩
  intro t ht
  exact ⟨(trace t ht).2.2.2.2.2.1,(trace t ht).2.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
