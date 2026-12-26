module
public import WindowTexActualR6StartupTerminalRetainingBankMaterial
public import WindowTexActualEpochGlobalCallerRowsMaterial
public import WindowTexActualProducerAwareAppendSentinelMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- In the actual current V=full→A-home→H→B startup bank, the
literal allocator terminal is the producer of the first A-home
scan row. The actual home local modes 0/1 live after the full
startup width and before H and B. These are the real phase-splice
embeddings from native R6 startup V, not absolute historical
mode-count guesses. -/
def texActualR6StartupSentinelProducerLocalMaterial (W : TexActualR6CoreWidthsMaterial)
    (allocatorStop : Fin W.startupModes) : Fin (texActualR6CoreRangeWidthMaterial W 0) :=
  phaseSpliceOldMode ((2+3)+(2+(4*(W.blocks+2)+16)+3)) allocatorStop

def texActualR6StartupSentinelHomeLocalMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 2) : Fin (texActualR6CoreRangeWidthMaterial W 0) :=
  phaseSpliceNewMode W.startupModes
    (phaseSpliceOldMode (2+(4*(W.blocks+2)+16)+3) (phaseSpliceOldMode 3 i))

def texActualR6StartupSentinelProducerEpochMaterial (q opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes) :
    Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing)
    (texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop))

def texActualR6StartupSentinelHomeEpochMaterial (q opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (i : Fin 2) :
    Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing)
    (texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W i))

theorem texActualR6StartupSentinelLocalValuesMaterial (W : TexActualR6CoreWidthsMaterial)
    (allocatorStop : Fin W.startupModes) (i : Fin 2) :
    (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop).val=allocatorStop.val ∧
    (texActualR6StartupSentinelHomeLocalMaterial W i).val=W.startupModes+i.val := ⟨rfl,rfl⟩

/-- The genuine selected allocator terminal, A scan live, and A
scan done addresses are distinct. The actual core-range and epoch
embedding preserve that exact finite separation. -/
theorem texActualR6StartupSentinelEpochDistinctMaterial (q opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes) :
    let producer:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    producer≠live ∧ producer≠done ∧ live≠done := by
  intro producer live done
  have pval : producer.val=q+texActualR6CoreOffsetMaterial W 0+allocatorStop.val := by
    change (texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)).val=_
    rw [texActualR6CoreModeValMaterial,(texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 0).1]
    rfl
  have hval (i : Fin 2) : (texActualR6StartupSentinelHomeEpochMaterial q opening closing W i).val=
      q+texActualR6CoreOffsetMaterial W 0+W.startupModes+i.val := by
    change (texActualR6CoreModeMaterial q W 0 (texActualR6StartupSentinelHomeLocalMaterial W i)).val=_
    rw [texActualR6CoreModeValMaterial,(texActualR6StartupSentinelLocalValuesMaterial W allocatorStop i).2]
    change q+texActualR6CoreOffsetMaterial W 0+(W.startupModes+i.val)=
      q+texActualR6CoreOffsetMaterial W 0+W.startupModes+i.val
    omega
  have lval : live.val=q+texActualR6CoreOffsetMaterial W 0+W.startupModes+0 := hval 0
  have dval : done.val=q+texActualR6CoreOffsetMaterial W 0+W.startupModes+1 := hval 1
  have room:=allocatorStop.isLt
  refine ⟨?_,?_,?_⟩
  · intro eq
    have h:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing)=>z.val) eq
    omega
  · intro eq
    have h:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing)=>z.val) eq
    omega
  · intro eq
    have h:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing)=>z.val) eq
    omega

/-- The actual producer-aware sentinel chooses these actual V
addresses in the fixed core+epoch table, including the existing
done mode's outgoing corner row. The appending operation changes
only the real producer, scan-live, and one new seen mode.
No old absolute mode count or hidden mode remapping is assumed. -/
def texActualR6StartupSentinelTableMaterial {q a b : Nat} (opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes)
    (coreEpoch : Table ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (home low : Fin a→Bool) :
    Table ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b :=
  texActualProducerAwareAppendSentinelTable coreEpoch
    (texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop)
    (texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0)
    (texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1) home low

theorem texActualR6StartupSentinelDoneRowMaterial {q a b : Nat} (opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes)
    (coreEpoch : Table ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (home low : Fin a→Bool) (x : Fin (2*a)) (y : Fin b) :
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let row:=coreEpoch done x y
    texActualR6StartupSentinelTableMaterial opening closing W allocatorStop coreEpoch home low
      (Fin.castSucc done) x y=⟨Fin.castSucc row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro done row
  have h:=texActualR6StartupSentinelEpochDistinctMaterial q opening closing W allocatorStop
  exact texActualProducerAwareAppendOtherRow coreEpoch
    (texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop)
    (texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0) done home low done x y h.2.1.symm h.2.2.symm

theorem texActualR6StartupSentinelEntryRowsMaterial {q a b : Nat} (opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial) (allocatorStop : Fin W.startupModes)
    (coreEpoch : Table ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (home low : Fin a→Bool) (i : Fin 4) (x : Fin (2*a)) (y : Fin b) (producing : i≠3) :
    let producer:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let row:=texActualSentinelEntryTable home low i x y
    texActualR6StartupSentinelTableMaterial opening closing W allocatorStop coreEpoch home low
      (texActualProducerSentinelMode producer live done i) x y=
        ⟨texActualProducerSentinelMode producer live done row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro producer live done row
  exact texActualProducerAwareAppendEntryRow coreEpoch producer live done home low i x y producing

end TwoTapes.Physical.Preparation
