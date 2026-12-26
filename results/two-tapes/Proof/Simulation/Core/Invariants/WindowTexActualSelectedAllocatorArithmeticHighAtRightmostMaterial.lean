module
public import WindowTexFixedBFrameSlotsCyclicTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual arithmetic counter only changes its count digit. -/
theorem texActualSlotCounterArithmeticHighRowMaterial {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (q : Fin 6) (x : Fin a) (y : Fin b) :
    F.hi ((texSlotCounterAdvanceTable F q x y).writeB)=F.hi y := by
  unfold texSlotCounterAdvanceTable
  split
  · exact F.hiPut _ _
  · split <;> rfl

/-- The actual K-pass navigation writes A but echoes the B word. -/
theorem texActualSlotNavigationEchoBRowMaterial {a b : Nat} (K : Nat)
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (q : Fin (K+1)) (x : Fin a) (y : Fin b) :
    (texSlotKNavTable K put lo hi q x y).writeB=y := by
  unfold texSlotKNavTable
  split
  · unfold texSlotNavPaintPassTable
    rw [ite_eq_left rfl]
  · rfl

/-- Every literal cyclic allocator row preserves the physical
arithmetic high delimiter, including the live counter writes. -/
theorem texActualSelectedAllocatorArithmeticHighRowMaterial {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (q : Fin (texFrameSlotsModeCount K)) (x : Fin a) (y : Fin b) :
    F.hi ((texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh q x y).writeB)=F.hi y := by
  unfold texFrameSlotsCyclicTable
  dsimp only
  split
  · split
    · exact texActualSlotCounterArithmeticHighRowMaterial F _ x y
    · rfl
  · split
    · split <;> rfl
    · split
      · split
        · rw [texActualSlotNavigationEchoBRowMaterial]
        · split <;> rfl
      · split
        · split <;> rfl
        · split
          · split <;> rfl
          · rfl

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Preservation of the actual arithmetic high field at every
physical prefix of the very same finite cyclic allocator. -/
theorem texActualSelectedAllocatorArithmeticHighEveryPrefixMaterial {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (c : Configuration (texFrameSlotsModeCount K) a b) :
    let T:=texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    ∀ t z,F.hi ((run T c t).tapeB z)=F.hi (c.tapeB z) := by
  intro T t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let cur:=run T c t
    have hstep : F.hi ((step T cur).tapeB z)=F.hi (cur.tapeB z) := by
      change F.hi (overwrite cur.tapeB cur.headB
        ((T cur.state (cur.tapeA cur.headA) (cur.tapeB cur.headB)).writeB) z)=_
      by_cases atHead : z=cur.headB
      · subst z
        rw [show overwrite cur.tapeB cur.headB
          ((T cur.state (cur.tapeA cur.headA) (cur.tapeB cur.headB)).writeB) cur.headB=
          (T cur.state (cur.tapeA cur.headA) (cur.tapeB cur.headB)).writeB from by
            unfold overwrite
            rw [ite_eq_left rfl]]
        exact texActualSelectedAllocatorArithmeticHighRowMaterial K F putFirst putLater shortLow shortHigh
          cur.state (cur.tapeA cur.headA) (cur.tapeB cur.headB)
      · unfold overwrite
        rw [ite_eq_right atHead]
    exact hstep.trans (ih z)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The physically produced rightmost arithmetic delimiter is
preserved through every paid row of this actual cyclic allocator. -/
theorem texActualSelectedAllocatorArithmeticHighAtRightmostMaterial {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (c : Configuration (texFrameSlotsModeCount K) a b)
    (u : Nat) (right : Int) (up : 0<u)
    (edge : c.headB+Int.ofNat (u-1)=right)
    (marks : ∀ i<u,F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u)) :
    let T:=texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    ∀ t,F.hi ((run T c t).tapeB right)=true := by
  intro T t
  have hi : u-1<u := by omega
  have eq : u-1+1=u := by omega
  have prior := marks (u-1) hi
  rw [edge,eq] at prior
  have marked : F.hi (c.tapeB right)=true := by simpa using prior
  exact (texActualSelectedAllocatorArithmeticHighEveryPrefixMaterial K F putFirst putLater shortLow shortHigh c t right).trans marked

end TwoTapes.Physical.Preparation
