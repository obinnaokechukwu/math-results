module
public import WindowTexActualMovingPhysicalInputMaterial
public import WindowTexActualMovingReturnedFitIndicesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The attained physical entering mark is in [2m,4m], hence the
actual entering virtual head is inside the predicted m tube.
The successful measured detector's same index criterion gives the
next tube, using its native exact equivalence. -/
theorem texActualMovingHeadTubeFromPhysicalIndexMaterial {k:Nat}
    (center logical:Fin k→Int)(reverse:Fin k→Bool)(head:Fin k→Nat)(m:Nat)
    (bounds:∀l,2*m≤head l∧head l≤4*m)
    (value:∀l,texActualOrientedWindowColumnMaterial (center l) m (reverse l) (head l)=logical l):
    ∀l,center l-Int.ofNat m≤logical l∧logical l≤center l+Int.ofNat m:=by
  intro l
  have h:=bounds l
  have lo:Int.ofNat (2*m)≤Int.ofNat (head l):=Int.ofNat_le.mpr h.1
  have hi:Int.ofNat (head l)≤Int.ofNat (4*m):=Int.ofNat_le.mpr h.2
  rw [←value]
  unfold texActualOrientedWindowColumnMaterial
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at lo hi ⊢
  split <;> omega

theorem texActualMovingPassingFitNextTubeMaterial {k:Nat}
    (center logical:Fin k→Int)(reverse:Fin k→Bool)(used head:Fin k→Nat)(m:Nat)
    (passed:texOriginalActualFitPrefixFailed m used head k=false)
    (criterion:∀l,(2*m+used l≤head l∧head l≤4*m+used l)↔
      (texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤logical l∧
        logical l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m)):
    ∀l,texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤logical l∧
      logical l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m:=by
  intro l
  apply (criterion l).mp
  by_contra h
  have failed:texOriginalActualFitPrefixFailed m used head k=true:=
    (texOriginalActualFitPrefixFailedRead m used head k).mpr ⟨l,l.isLt,h⟩
  rw [passed] at failed
  contradiction

end TwoTapes.Physical.Preparation
