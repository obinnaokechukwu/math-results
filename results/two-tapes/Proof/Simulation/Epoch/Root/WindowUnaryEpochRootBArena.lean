module

public import WindowUnaryShortPlacementGeometry

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- A concrete linear arena choice matching the recursive B-space
argument. These are computed coordinates of the selected root
workspace; they are not claims about an arbitrary caller grant. -/
def epochBChosenSpan (blocks L : Nat) : Nat := 2*(blocks+6)*L

def epochBChosenRead (Bp : Int) (blocks L : Nat) (z : Int) : Prop :=
  ∃ i : Nat, i<epochBChosenSpan blocks L ∧ z=Bp+Int.ofNat i

def epochBChosenRulerWrite (Bp : Int) (h L m blocks : Nat) (z : Int) : Prop :=
  ∃ i : Nat, i<m ∧ z=Bp+Int.ofNat (shortPlacementRulerOffset h L m blocks+i)

/-- The actual recursive branch uses m≤L/2. The parent prefix and
one reusable child reservation fit inside the selected linear
root arena; it is not a sum of b child reservations. -/
theorem epochBChosenNestedArenaFits (h L m blocks : Nat)
    (headerFits : h≤L) (positive : 0<m) (recursive : 2*m≤L) :
    shortPlacementChildOffset h L m blocks+epochBChosenSpan blocks m≤epochBChosenSpan blocks L := by
  have big : 0<L := by omega
  have short : m≤L := by omega
  have localFit : blocks*m≤blocks*L := Nat.mul_le_mul_left blocks short
  have expanded : (blocks+6)*L=blocks*L+6*L := Nat.add_mul _ _ _
  have parent : shortPlacementChildOffset h L m blocks≤(blocks+6)*L := by
    unfold shortPlacementChildOffset shortPlacementLocalStart
    omega
  have child : epochBChosenSpan blocks m≤(blocks+6)*L := by
    unfold epochBChosenSpan
    calc
      2*(blocks+6)*m=(blocks+6)*(2*m) := by rw [Nat.mul_comm 2 (blocks+6),Nat.mul_assoc]
      _≤(blocks+6)*L := Nat.mul_le_mul_left _ recursive
  have total : epochBChosenSpan blocks L=2*((blocks+6)*L) := Nat.mul_assoc _ _ _
  omega

/-- Derive every necessary corridor read and dedicated ruler write
for the concrete chosen root arena, not for arbitrary predicates.
The exact local ruler block is strictly before the child suffix
and leaves the parent return cell untouched. -/
theorem epochBChosenRootPlacementLayout (Bp : Int) (h L m blocks : Nat)
    (headerFits : h≤L) (positive : 0<m) (recursive : 2*m≤L) (enough : 2≤blocks) :
    ShortPlacementBCorridorLease Bp h L m blocks
      (epochBChosenRead Bp blocks L) (epochBChosenRulerWrite Bp h L m blocks) ∧
    (∀ z : Int, epochBChosenRulerWrite Bp h L m blocks z →
      z<Bp+Int.ofNat (shortPlacementChildOffset h L m blocks)-1) := by
  obtain ⟨_,last,separate⟩ := shortPlacementGeometry h L m blocks positive enough
  have room := epochBChosenNestedArenaFits h L m blocks headerFits positive recursive
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    refine ⟨i,?_,rfl⟩
    omega
  · intro i hi
    exact ⟨i,hi,rfl⟩
  · intro z placed
    obtain ⟨i,hi,eq⟩ := placed
    have split := separate i hi
    have gap : Int.ofNat (shortPlacementRulerOffset h L m blocks+i)+1 <
        Int.ofNat (shortPlacementChildOffset h L m blocks) := by
      have lift := Int.ofNat_lt.mpr split
      change Int.ofNat (shortPlacementRulerOffset h L m blocks+i+1) <
        Int.ofNat (shortPlacementChildOffset h L m blocks) at lift
      have cast : Int.ofNat (shortPlacementRulerOffset h L m blocks+i+1) =
          Int.ofNat (shortPlacementRulerOffset h L m blocks+i)+1 :=
        Int.natCast_add (shortPlacementRulerOffset h L m blocks+i) 1
      rw [cast] at lift
      exact lift
    rw [eq]
    omega

/-- Section 6's bounded source geometry for one stationary record.
Every one of its 4N+1 actual input positions is within the fresh
[-3N,3N] epoch guides if its observed original head has the
required N−1 drift bound. This does not create a head mark or load
a record; those are subsequent physical steps. -/
theorem epochStationarySourceColumn (N i : Nat) (center : Int)
    (left : -Int.ofNat (N-1)≤center) (right : center≤Int.ofNat (N-1))
    (inRecord : i<4*N+1) :
    let x := center-2*Int.ofNat N+Int.ofNat i;
    (-3 : Int)*Int.ofNat N≤x ∧ x≤3*Int.ofNat N := by
  intro x
  have headBound : Int.ofNat (N-1)≤Int.ofNat N := Int.ofNat_le.mpr (Nat.sub_le _ _)
  have inside : i≤4*N := by omega
  have castBound : Int.ofNat i ≤ Int.ofNat (4*N) := Int.ofNat_le.mpr inside
  have castFour : Int.ofNat (4*N)=4*Int.ofNat N := Int.natCast_mul 4 N
  rw [castFour] at castBound
  have zero : 0≤Int.ofNat i := Int.natCast_nonneg _
  dsimp only [x]
  omega

end TwoTapes.Physical.Preparation
