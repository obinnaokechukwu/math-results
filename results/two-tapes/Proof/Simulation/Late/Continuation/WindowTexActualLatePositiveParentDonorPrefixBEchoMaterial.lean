module
public import WindowTexActualLateDirectPositiveThroughRecordIngressMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real initial ten-state positive late donor/header exit only
reads the parent B word: the corrected exponent is written on A.
The static physical read-only B proof gives exact whole B echo on
every actual paid prefix, not merely the terminal. -/
theorem texActualLatePositiveParentDonorPrefixBEchoMaterial {p h b:Nat}
    (hp:0<p) (hh:0<h) (home live low high originalLast:Fin b→Bool)
    (c:Configuration 2 (2*TexOriginalDirectDonorA p h) b) :
    let A:=2*TexOriginalDirectDonorA p h
    let H:=texChildHeaderPackedWriter hh
    let donor:=fun w:Fin A=>texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
    let seek:=texOriginalWritebackParkedBLeftTable (a:=A) home
    let copy:=texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
    let back:=unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
    let author:=phaseSpliceTable copy back (1:Fin 2) (0:Fin 4)
    let load:=phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2))
    let parent:=phaseSpliceTable load (unaryBHeaderExitTable originalLast)
      (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3:Fin 4))) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    ∀ t, (run parent seed t).tapeB=c.tapeB := by
  intro A H donor seek copy back author load parent seed
  let obs:=fun _:Fin A=>()
  have seekRows : ∀ q x y,obs (seek q x y).writeA=obs x ∧ id (seek q x y).writeB=id y := by
    intro q x y
    unfold seek texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have copyRows : ∀ q x y,obs (copy q x y).writeA=obs x ∧ id (copy q x y).writeB=id y := by
    intro q x y
    unfold copy texOriginalCorrectedDonorCopyTable
    split <;> exact ⟨rfl,rfl⟩
  have seekBack (side:SeekSide):∀ q x y,
      obs (taggedSeekTable side .reverse (fun w=>H.first (donor w)) low q x y).writeA=obs x ∧
      id (taggedSeekTable side .reverse (fun w=>H.first (donor w)) low q x y).writeB=id y := by
    intro q x y
    unfold taggedSeekTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have backRows : ∀ q x y,obs (back q x y).writeA=obs x ∧ id (back q x y).writeB=id y := by
    unfold back unaryShortTwoRewindTable
    exact texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ obs id (seekBack .a) (seekBack .b)
  have authorRows:=texActualLateBranchSpliceWriteCustodyMaterial copy back (1:Fin 2) (0:Fin 4) obs id copyRows backRows
  have loadRows:=texActualLateBranchSpliceWriteCustodyMaterial seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2)) obs id seekRows authorRows
  have exitRows:∀ q x y,obs (unaryBHeaderExitTable originalLast q x y).writeA=obs x ∧
      id (unaryBHeaderExitTable originalLast q x y).writeB=id y := by
    intro q x y
    unfold unaryBHeaderExitTable
    split <;> exact ⟨rfl,rfl⟩
  have parentRows:∀ q x y,obs (parent q x y).writeA=obs x ∧ id (parent q x y).writeB=id y :=
    texActualLateBranchSpliceWriteCustodyMaterial load (unaryBHeaderExitTable originalLast) _ _ obs id loadRows exitRows
  intro t
  funext z
  exact (texActualLateProjectedRowRunCustodyMaterial parent obs id parentRows seed t).2 z

end TwoTapes.Physical.Preparation
