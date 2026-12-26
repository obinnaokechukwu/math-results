module
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every actual allocated moving slot lies in its real parent A rectangle.
The selected 4m+1 staging strip is within that same slot, for any real slot
index, not merely first moving index 1. -/
theorem texActualMovingSlotRectGrantMaterial
    (s K j:Nat) (Kroom:8≤K) (live:j<2^texShortScale s)
    (A1:Int) (ownsA writesA:Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let Aj:=A1+Int.ofNat (j*(K*m))
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    ∀ i≤4*m,ownsA (Aj+Int.ofNat i)∧writesA (Aj+Int.ofNat i) :=by
  intro L m Aj rect i hi
  have mp:0<m:=Nat.two_pow_pos _
  have wide:8*m≤K*m:=Nat.mul_le_mul_right m Kroom
  have inside:i<K*m:=by omega
  have partBound:j*(K*m)+i<(j+1)*(K*m):=by rw [Nat.add_mul,Nat.one_mul]; omega
  have total:(j+1)*(K*m)≤2^texShortScale s*(K*m):=Nat.mul_le_mul_right _ (Nat.succ_le_of_lt live)
  have scale:2^texShortScale s*(K*m)=K*L:=by
    calc
      _=K*(2^texShortScale s*m):=by ac_rfl
      _=K*L:=congrArg (fun z:Nat=>K*z) (texLiteralAllocatorWidthTimesSlots s).1
  have index:j*(K*m)+i<K*L:=partBound.trans_le (total.trans_eq scale)
  have addr:Aj+Int.ofNat i=A1+Int.ofNat (j*(K*m)+i):=by
    dsimp only [Aj]
    have hc:Int.ofNat (j*(K*m)+i)=Int.ofNat (j*(K*m))+Int.ofNat i:=(Int.ofNat_add_ofNat _ _).symm
    rw [hc]
    omega
  rw [addr]
  exact rect _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
    (Int.add_lt_add_left (Int.ofNat_lt.mpr index) _)

end TwoTapes.Physical.Preparation
