module
public import WindowTexActualExpandedLocalWindowAddresses
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact historical saved-strip band S=W+7m+1,...,W+8m,
now placed in the revised physically enlarged local interval.
It is disjoint from the entire 6m+1 W and from the actual
short ruler and at-most-two-short-width arithmetic strip near
Bc-2. The original retained-stage is on A, not a conflicting
live B buffer. This is address geometry, not a saver author. -/
theorem texActualExpandedSavedBandSeparation
    (n m u : Nat) (W : Int) (mp : 0<m) (up : 0<u) (small : u≤2*m) (blocks : 10≤n) :
    let S := W+Int.ofNat (7*m+1)
    let B0 := W+Int.ofNat ((n+1)*m-1)
    let Bc := W+Int.ofNat ((n+2)*m)
    let arithLow := Bc-2-Int.ofNat (u-1)
    (∀ i≤6*m,∀ j<m,W+Int.ofNat i<S+Int.ofNat j) ∧
    (∀ i<m,S+Int.ofNat i<B0 ∧ S+Int.ofNat i<arithLow) ∧
    (∀ i≤8*m,W+Int.ofNat i<Bc-1) ∧
    (∀ i<u,arithLow+Int.ofNat i≤Bc-2) ∧
    W<arithLow := by
  intro S B0 Bc arithLow
  have big : (n+1)*m≥11*m := Nat.mul_le_mul_right m (by omega)
  have bigger : (n+2)*m≥12*m := Nat.mul_le_mul_right m (by omega)
  have eq : (n+1)*m-1+1=(n+1)*m := by
    have h := Nat.mul_pos (by omega : 0<n+1) mp
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    change W+(i:Int)<W+((7*m+1:Nat):Int)+(j:Int)
    omega
  · intro i hi
    change W+((7*m+1:Nat):Int)+(i:Int)<W+(((n+1)*m-1:Nat):Int) ∧
      W+((7*m+1:Nat):Int)+(i:Int)<W+(((n+2)*m:Nat):Int)-2-((u-1:Nat):Int)
    omega
  · intro i hi
    change W+(i:Int)<W+(((n+2)*m:Nat):Int)-1
    omega
  · intro i hi
    dsimp [arithLow]
    omega
  · change W<W+(((n+2)*m:Nat):Int)-2-((u-1:Nat):Int)
    omega

end TwoTapes.Physical.Preparation
