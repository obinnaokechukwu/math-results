module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

def shortPlacementLocalStart (h L : Nat) : Nat := h+(4*L+1)
def shortPlacementChildOffset (h L m blocks : Nat) : Nat := shortPlacementLocalStart h L+blocks*m
def shortPlacementRulerOffset (h L m blocks : Nat) : Nat := shortPlacementLocalStart h L+((blocks-1)*m-1)

/-- Explicit parent-frame lease needed for actual corridor and
deposit. It is separate from the call's already checked entrance
scratch prefix. A frame read grant and a dedicated local
ruler-component write grant are two different inputs. -/
structure ShortPlacementBCorridorLease (Bp : Int) (h L m blocks : Nat)
    (ownsB rulerScratchB : Int → Prop) : Prop where
  read : ∀ i : Nat, i≤shortPlacementRulerOffset h L m blocks+(m-1) → ownsB (Bp+Int.ofNat i)
  rulerWrite : ∀ i : Nat, i<m → rulerScratchB
    (Bp+Int.ofNat (shortPlacementRulerOffset h L m blocks+i))

/-- For this concrete local-ruler allocation, every ruler cell
is local and its high is exactly two before the child entrance.
The instruction at Bc−1 and the child entrance are not ruler cells. -/
theorem shortPlacementGeometry (h L m blocks : Nat) (positive : 0<m) (enough : 2≤blocks) :
    shortPlacementLocalStart h L≤shortPlacementRulerOffset h L m blocks ∧
    shortPlacementRulerOffset h L m blocks+(m-1)+2=shortPlacementChildOffset h L m blocks ∧
    (∀ i : Nat, i<m → shortPlacementRulerOffset h L m blocks+i+1<shortPlacementChildOffset h L m blocks) := by
  have factor : blocks-1+1=blocks := by omega
  have total := Nat.add_mul (blocks-1) 1 m
  rw [factor,Nat.one_mul] at total
  have used : 0<(blocks-1)*m := Nat.mul_pos (by omega) positive
  have last : shortPlacementRulerOffset h L m blocks+(m-1)+2=shortPlacementChildOffset h L m blocks := by
    unfold shortPlacementRulerOffset shortPlacementChildOffset
    omega
  refine ⟨Nat.le_add_right _ _,last,?_⟩
  intro i hi
  omega

/-- This is an accounting identity/bound for the selected drive,
rewind, and copy split, not an existence proof for those runs. -/
theorem shortPlacementCorridorBound (h L m blocks : Nat) (headFits : h≤L) (rulerFits : m≤L)
    (enough : 2≤blocks) :
    h+8*L+1+2*(blocks-1)*m+m≤(2*blocks+8)*L+1 := by
  have fits : (2*(blocks-1))*m≤(2*(blocks-1))*L :=
    Nat.mul_le_mul_left _ rulerFits
  have regroup := Nat.add_mul (2*(blocks-1)) 9 L
  have factor : 2*(blocks-1)+9=2*blocks+7 := by omega
  rw [factor] at regroup
  have right := Nat.add_mul (2*blocks+7) 1 L
  rw [Nat.one_mul,show 2*blocks+7+1=2*blocks+8 by omega] at right
  have linear : 9*L=8*L+L := by omega
  omega

end TwoTapes.Physical.Preparation
