module
public import WindowTexActualR6MovingPostFourPieceMaterial
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original all-moving terminal positions in the real fixed
all-lane bank, no inferred mode offset. -/
theorem texActualR6OriginalWritebackTerminalValuesMaterial (k:Nat) :
    (texOriginalActualAllMovingWritebackPositiveStop k).val+2=texActualR6MovingPostWritebackCountMaterial k ∧
    (texOriginalActualAllMovingWritebackNegativeStop k).val+1=texActualR6MovingPostWritebackCountMaterial k := by
  constructor
  · change (k+116)*(k-1)+(k+116-2)+2=(k+116)*(k-1+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · change (k+116)*(k-1)+(k+116-1)+1=(k+116)*(k-1+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega

/-- Read off exactly the four measured first-hit inputs from the
native local bank results, retaining the actual runs and paid cuts.
No next chart or whole-program execution is a premise. -/
theorem texActualR6PostFourMeasuredFromNativeMaterial {a b k : Nat}
    (C:TexActualR6MovingPostBanksMaterial k a b) (base:Configuration 2 a b)
    (rPaid wPaid bPaid dPaid:Nat) (ownsA ownsB:Int→Prop)
    (resetRun:let rs:=texActualPostResetSeedMaterial base
      TexOriginalMeasuredWriteBank C.countdown rs rPaid (run C.countdown rs rPaid) ownsA ownsB)
    (resetStop:(run C.countdown (texActualPostResetSeedMaterial base) rPaid).state=(15:Fin 17))
    (wallRun:let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let ws:=texActualPostWallSeedMaterial mid
      TexOriginalMeasuredWriteBank C.wall ws wPaid (run C.wall ws wPaid) ownsA ownsB)
    (wallStop:let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      (run C.wall (texActualPostWallSeedMaterial mid) wPaid).state=(9:Fin 10))
    (writebackFirst:let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
      ∀ t<bPaid,let i:=(run C.writeback (texActualPostWritebackSeedMaterial k wall) t).state
        i≠texOriginalActualAllMovingWritebackPositiveStop k∧i≠texOriginalActualAllMovingWritebackNegativeStop k)
    (writebackStop:let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
      let i:=(run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid).state
      i=texOriginalActualAllMovingWritebackPositiveStop k∨i=texOriginalActualAllMovingWritebackNegativeStop k)
    (decisionFirst:let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
      let written:=run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
      ∀ t<dPaid,let i:=(run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).state
        i≠(15:Fin 20) ∧ i≠(19:Fin 20)) :
    TexActualR6PostFourMeasuredMaterial C base rPaid wPaid bPaid dPaid := by
  have values:=texActualR6OriginalWritebackTerminalValuesMaterial k
  refine ⟨?_,resetStop,?_,wallStop,?_,?_,?_⟩
  · intro t ht ne
    have e:(run C.countdown (texActualPostResetSeedMaterial base) t).state=(15:Fin 17):=Fin.ext ne
    exact resetRun.first t ht (e.trans resetStop.symm)
  · intro mid t ht ne
    have e:(run C.wall (texActualPostWallSeedMaterial mid) t).state=(9:Fin 10):=Fin.ext ne
    exact wallRun.first t ht (e.trans wallStop.symm)
  · intro mid wall t ht i
    have ne:=writebackFirst t ht
    constructor
    · intro eq
      apply ne.1
      exact Fin.ext (Nat.add_right_cancel (eq.trans values.1.symm))
    · intro eq
      apply ne.2
      exact Fin.ext (Nat.add_right_cancel (eq.trans values.2.symm))
  · intro mid wall i
    rcases writebackStop with p|n
    · left
      exact (congrArg (fun x=>x.val+2) p).trans values.1
    · right
      exact (congrArg (fun x=>x.val+1) n).trans values.2
  · intro mid wall written t ht i
    have ne:=decisionFirst t ht
    exact ⟨fun h=>ne.1 (Fin.ext h),fun h=>ne.2 (Fin.ext h)⟩

end TwoTapes.Physical.Preparation
