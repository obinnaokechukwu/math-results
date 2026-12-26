module

public import WindowTexParentReturnSingletonCodecLease
public import WindowTexExactEpochChosenRootPlacementLease

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Caller authoring ABI. This is deliberately not inferred from
UnaryCountCodec.putCount, whose specification preserves the header
view. preserved is everything the caller is not permitted to edit. -/
structure TexChildHeaderWriter (b payload : Nat) where
  preserved : Fin b → Fin payload
  token : Fin b → Bool
  first : Fin b → Bool
  last : Fin b → Bool
  put : Fin b → Bool → Bool → Fin b
  exact : ∀ w f l, token (put w f l)=true ∧
    first (put w f l)=f ∧ last (put w f l)=l ∧ preserved (put w f l)=preserved w

/-- For the first child token, inspect the protected short A guide.
If m=1 this is a unit frame and no nonunit token is written.
Otherwise inspect A+1, author the first token at Bc with its last
bit equal to that high observation, then return A to the entrance. -/
def texChildFirstHeaderTable {a b payload : Nat} (highA : Fin a → Bool)
    (H : TexChildHeaderWriter b payload) : Table 4 a b :=
  fun q x y => if q=0 then
    if highA x then ⟨2,x,y,.stay,.stay⟩ else ⟨1,x,y,.right,.stay⟩
  else if q=1 then ⟨3,x,H.put y true (highA x),.left,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

def texChosenChildHeaderWrite (Bp : Int) (s L m e blocks : Nat) (z : Int) : Prop :=
  ∃ i : Nat, i<e ∧ z=unaryCountAddress Bp (shortPlacementChildOffset s L m blocks+i)

/-- The parent owns the first nonunit header address under this explicit
child header subfield selection, not under the disjoint return grant.
The prospective child frame is not yet activated. -/
theorem texChosenFirstChildHeaderField (Bp : Int) (s blocks : Nat)
    (positive : 0<s) (enough : 2≤blocks) (nonunit : 0<texShortExponent s) :
    let L := 2^s
    let m := 2^texShortExponent s
    let Bc := unaryCountAddress Bp (shortPlacementChildOffset s L m blocks)
    let BHeader := texChosenChildHeaderWrite Bp s L m (texShortExponent s) blocks
    BHeader Bc ∧ epochBChosenRead Bp blocks L Bc ∧
    (∀ z, BHeader z → ¬texChosenParentReturnWrite Bp s L m blocks z) := by
  intro L m Bc BHeader
  obtain ⟨_,_,readBc,_,_⟩ := texChosenParentReturnFieldLease Bp s blocks positive enough
  refine ⟨?_,readBc,?_⟩
  · refine ⟨0,nonunit,?_⟩
    unfold Bc
    rw [Nat.add_zero]
  · intro z header ret
    obtain ⟨i,_,eq⟩ := header
    change z=Bc-1 at ret
    have cast : Int.ofNat (shortPlacementChildOffset s L m blocks+i) =
        Int.ofNat (shortPlacementChildOffset s L m blocks)+Int.ofNat i := Int.natCast_add _ _
    change z=Bp+Int.ofNat (shortPlacementChildOffset s L m blocks+i) at eq
    change z=Bp+Int.ofNat (shortPlacementChildOffset s L m blocks)-1 at ret
    rw [cast] at eq
    have nonnegative : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega

end TwoTapes.Physical.Preparation
