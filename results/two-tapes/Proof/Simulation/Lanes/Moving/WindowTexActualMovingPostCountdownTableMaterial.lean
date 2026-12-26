module
public import WindowTexOriginalActualMovingPostAdvanceWallTables
public import WindowTexOriginalActualCountdownCopyMeasured
public import WindowTexOriginalActualCountdownWalkOne

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualWritebackCountdownResetTable {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (G : TexSlotCounterLens b b) (guide : Fin b→Bool) (low : Fin a→Bool) :
    Table 17 a b :=
  let near:=texOriginalRetainedSeekParentRight (a:=a) guide
  let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
    (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
  let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
  let copy:=texOriginalActualCountdownCopyTable F G
  let rBack:=texOriginalWritebackParkedBLeftTable (a:=a) G.lo
  let first:=phaseSpliceTable route copy (5:Fin 6) (0:Fin 2)
  let second:=phaseSpliceTable first rBack (7:Fin 8) (0:Fin 2)
  phaseSpliceTable second (texOriginalActualCountdownWalkTable G low) (9:Fin 10) (0:Fin 7)

def texOriginalActualWritebackCountdownResetStop : Fin 17 := 15


end TwoTapes.Physical.Preparation
