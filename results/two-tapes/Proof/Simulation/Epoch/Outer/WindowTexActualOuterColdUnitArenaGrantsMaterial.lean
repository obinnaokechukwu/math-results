module
public import WindowTexActualOuterEpochEnlargedArenaGrantsMaterial
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The cold unit's actual ownership, write grants and minimum
boundary price are instances of the same enlarged fixed arena and
global price used thereafter. The old compact unit I1 rectangle is
a genuine subrectangle of the enlarged B arena, not an equality
of the two fixed programs or their physical layouts. -/
theorem texActualOuterColdUnitArenaGrantsMaterial (k K startupConstant : Nat) (D0 : Int) :
    let n:=k+10
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin:Fin 2→Int:=fun i=>if i=0 then 0 else D0
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^0)
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^0)
    let price:=texOriginalActualFixedGlobalPrice k K n startupConstant
    (15≤price) ∧
    (∀ z,(-2:Int)≤z → z≤2 → ownsA z) ∧
    (∀ i≤4,ownsB (D0+Int.ofNat i)) ∧
    ownsA 0 ∧ ownsB (D0-1) ∧
    (∀ z,0≤z → z<Int.ofNat K → ownsA z) ∧
    (∀ z,D0≤z → z<D0+Int.ofNat (n+15) → ownsB z) ∧
    (∀ z,D0≤z → z<D0+Int.ofNat (k+15) → ownsB z) :=by
  intro n arena origin ownsA ownsB price
  have bounds:=texActualOuterEpochEnlargedArenaGrantsMaterial k K 0 D0
  obtain ⟨a,b,header,slot,frame⟩:=bounds
  have cost:= (texOriginalActualFixedGlobalPriceCoversBills k K n startupConstant).2.1
  have nearA (z : Int) (lo : (-2:Int)≤z) (hi : z≤2) : ownsA z:=
    a z (by change (-3:Int)*1≤z; omega) (by change z≤(3:Int)*1; omega)
  have nearB (i : Nat) (hi : i≤4) : ownsB (D0+Int.ofNat i):=
    b i (by simpa only [Nat.pow_zero,Nat.mul_one] using hi)
  have lowB : ownsB (D0-1):=header 1 (by decide)
  have slot' (z : Int) (lo : 0≤z) (hi : z<Int.ofNat K) : ownsA z:=slot z lo (by simpa only [Nat.pow_zero,Nat.mul_one] using hi)
  have frame' (z : Int) (lo : D0≤z) (hi : z<D0+Int.ofNat (n+15)) : ownsB z:=by
    apply frame z
    · simpa only [show Int.ofNat 0=(0:Int) from rfl,Int.sub_zero] using lo
    · simpa only [show Int.ofNat 0=(0:Int) from rfl,Int.sub_zero,Nat.pow_zero,Nat.mul_one] using hi
  refine ⟨by omega,nearA,nearB,nearA 0 (by decide) (by decide),lowB,slot',frame',?_⟩
  intro z lo hi
  have cap : Int.ofNat (k+15)≤Int.ofNat (n+15):=Int.ofNat_le.mpr (by dsimp [n]; omega)
  exact frame' z lo (by omega)

end TwoTapes.Physical.Preparation
