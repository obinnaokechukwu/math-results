module
public import WindowUnaryShortPlacementGeometry
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Concrete address arithmetic for the enlarged original local area.
The moving window has 6m+1 addressable cells, not 6m. The final
short ruler starts one cell before the nominal last block. Its
actual deposit ends at Bc−2, leaving the opcode at Bc−1 and
the child header at Bc untouched. The additional reserve interval
here is only capacity; it does not claim any saved-strip author. -/
theorem texActualExpandedLocalWindowAddresses
    (L m n e reserve : Nat) (base : Int) (mp : 0<m) (he : e≤m)
    (enough : 8+reserve≤n) :
    let W := base+Int.ofNat (4*L+1)
    let B0 := base+Int.ofNat (4*L+1+((n+1)*m-1))
    let Bc := base+Int.ofNat (4*L+1+(n+2)*m)
    let H := (n+2)*m+e+4*m
    (∀ i≤6*m,W+Int.ofNat i<B0) ∧
    (∀ i<reserve*m, W+Int.ofNat (6*m+1+i)<B0) ∧
    (∀ left j,left≤2*m → j<4*m+1 →
      W≤W+Int.ofNat (left+j) ∧ W+Int.ofNat (left+j)<B0) ∧
    B0+Int.ofNat (m-1)=Bc-2 ∧
    (∀ i<m,B0≤B0+Int.ofNat i ∧ B0+Int.ofNat i<Bc-1) ∧
    6*m≤H ∧ H≤(n+7)*m ∧
    Bc+Int.ofNat e+Int.ofNat (4*m)=W+Int.ofNat H := by
  intro W B0 Bc H
  have hp : 0<(n+1)*m := Nat.mul_pos (by omega) mp
  have hq : (n+1)*m≥(9+reserve)*m :=
    Nat.mul_le_mul_right m (by omega)
  have hq' : (9+reserve)*m=9*m+reserve*m := Nat.add_mul _ _ _
  rw [hq'] at hq
  have expand : (n+2)*m=(n+1)*m+m := by
    rw [show n+2=(n+1)+1 by omega,Nat.add_mul,Nat.one_mul]
  have expand2 : (n+7)*m=(n+2)*m+5*m := by
    rw [show n+7=(n+2)+5 by omega,Nat.add_mul]
  have stride : (n+1)*m-1+1=(n+1)*m := by omega
  have small : m-1+1=m := by omega
  have low : B0+Int.ofNat (m-1)=Bc-2 := by
    change base+(((4*L+1+((n+1)*m-1)):Nat):Int)+((m-1:Nat):Int)=
      base+(((4*L+1+(n+2)*m):Nat):Int)-2
    omega
  have window (i : Nat) (hi : i≤6*m) : W+Int.ofNat i<B0 := by
    change base+((4*L+1:Nat):Int)+(i:Int)<base+(((4*L+1+((n+1)*m-1)):Nat):Int)
    omega
  refine ⟨window,?_,?_,low,?_,?_,?_,?_⟩
  · intro i hi
    change base+((4*L+1:Nat):Int)+((6*m+1+i:Nat):Int)<base+(((4*L+1+((n+1)*m-1)):Nat):Int)
    omega
  · intro left j hl hj
    refine ⟨?_,window _ (by omega)⟩
    change W≤W+((left+j:Nat):Int)
    omega
  · intro i hi
    have bound : i≤m-1 := by omega
    constructor
    · change B0≤B0+(i:Int)
      omega
    · have edge := low
      change B0+((m-1:Nat):Int)=Bc-2 at edge
      change B0+(i:Int)<Bc-1
      omega
  · dsimp [H]
    rw [expand]
    omega
  · dsimp [H]
    rw [expand2]
    omega
  · change base+((4*L+1+(n+2)*m:Nat):Int)+(e:Int)+((4*m:Nat):Int)=
      base+((4*L+1:Nat):Int)+(((n+2)*m+e+4*m:Nat):Int)
    omega

end TwoTapes.Physical.Preparation
