module
public import WindowPhysicalConservativePhaseSplice
public import WindowTexActualR6MountedMovingRangeSubBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual scanned-row preservation implies all-cell field custody
on every literal run prefix, including legitimate modifications to
non-observed packed digits. -/
theorem texActualLateProjectedRowRunCustodyMaterial {n a b : Nat} {α β : Type}
    (T : Table n a b) (Aobs : Fin a→α) (Bobs : Fin b→β)
    (held : ∀ q x y,Aobs (T q x y).writeA=Aobs x ∧ Bobs (T q x y).writeB=Bobs y)
    (seed : Configuration n a b) :
    ∀ t, (∀ z,Aobs ((run T seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (∀ z,Bobs ((run T seed t).tapeB z)=Bobs (seed.tapeB z)) := by
  intro t
  induction t with
  | zero => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | succ t ih =>
    let y:=run T seed t
    have row:=held y.state (y.tapeA y.headA) (y.tapeB y.headB)
    constructor
    · intro z
      change Aobs (overwrite y.tapeA y.headA (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeA z)=Aobs (seed.tapeA z)
      by_cases hit : z=y.headA
      · rw [overwrite,ite_eq_left hit,row.1,hit]
        exact ih.1 y.headA
      · rw [overwrite,ite_eq_right hit]
        exact ih.1 z
    · intro z
      change Bobs (overwrite y.tapeB y.headB (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeB z)=Bobs (seed.tapeB z)
      by_cases hit : z=y.headB
      · rw [overwrite,ite_eq_left hit,row.2,hit]
        exact ih.2 y.headB
      · rw [overwrite,ite_eq_right hit]
        exact ih.2 z

/-- Exact mounted real replay preserves the same physical field on
all its actually attained prefixes; no additional clock or run. -/
theorem texActualLateProjectedMountedRunCustodyMaterial {n Q a b : Nat} {α β : Type}
    (T : Table n a b) (S : Table Q a b) (mode : Fin n→Fin Q)
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (held : ∀ q x y,Aobs (T q x y).writeA=Aobs x ∧ Bobs (T q x y).writeB=Bobs y)
    (seed : Configuration n a b) (reached : Configuration Q a b) (paid : Nat)
    (seam : reached=texActualMovingRetagCfgMaterial mode seed)
    (replay : ∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode (run T seed t)) :
    ∀ t≤paid,(∀ z,Aobs ((run S reached t).tapeA z)=Aobs (reached.tapeA z)) ∧
      (∀ z,Bobs ((run S reached t).tapeB z)=Bobs (reached.tapeB z)) := by
  intro t ht
  have localHeld:=texActualLateProjectedRowRunCustodyMaterial T Aobs Bobs held seed t
  have seedA : reached.tapeA=seed.tapeA := congrArg Configuration.tapeA seam
  have seedB : reached.tapeB=seed.tapeB := congrArg Configuration.tapeB seam
  rw [replay t ht,seedA,seedB]
  exact localHeld

end TwoTapes.Physical.Preparation
