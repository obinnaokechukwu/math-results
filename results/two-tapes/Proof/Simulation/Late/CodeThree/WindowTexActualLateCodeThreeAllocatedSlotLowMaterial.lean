module
public import WindowTexFixedBFrameSlotsActualRuntimePaintedGuides
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original actually painted allocation gives literal local
low observations for the current physical slot index. -/
theorem texActualLateCodeThreeAllocatedSlotLowMaterial {q Q a b:Nat}
    (K m slots j:Nat) (live:j<slots)
    (putFirst putLater:Fin a→Bool→Bool→Fin a)
    (allocatedSeed:Configuration 6 a b) (allocated:Configuration q a b)
    (current:Configuration Q a b)
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed slots allocated)
    (low:Fin a→Bool)
    (readFirst:∀ w lo hi,low (putFirst w lo hi)=lo)
    (readLater:∀ w lo hi,low (putLater w lo hi)=lo)
    (atA:current.headA=allocatedSeed.headA+Int.ofNat (j*(K*m))) :
    ∀ i<K*m,low (allocated.tapeA (current.headA+Int.ofNat i))=decide (i=0) := by
  intro i hi
  have addr:current.headA+Int.ofNat i=allocatedSeed.headA+Int.ofNat (j*(K*m)+i):=by
    rw [atA]
    rw [Int.add_assoc]
    exact congrArg (fun z=>allocatedSeed.headA+z) (Int.ofNat_add_ofNat _ _)
  rw [addr]
  have word:=guides j live i hi
  change allocated.tapeA (allocatedSeed.headA+Int.ofNat (j*(K*m)+i))=
    (if j=0 then putFirst else putLater) (allocatedSeed.tapeA (allocatedSeed.headA+Int.ofNat (j*(K*m)+i)))
      (decide (i=0)) (decide (i+1=K*m)) at word
  rw [word]
  by_cases first:j=0
  · rw [ite_eq_left first,readFirst]
  · rw [ite_eq_right first,readLater]

end TwoTapes.Physical.Preparation
