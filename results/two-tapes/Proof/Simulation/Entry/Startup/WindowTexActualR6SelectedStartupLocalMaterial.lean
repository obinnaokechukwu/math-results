module
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualSelectedFullStartupOuterTable

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The current actual selected startup width is read from the
native fixed outer startup factory, not a historical opaque mode
count. Other finite physical bank widths are the chosen factory
widths, never runtime recursion data. -/
def texActualR6SelectedStartupWidthsMaterial (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    TexActualR6CoreWidthsMaterial :=
  ⟨blocks,K,k,movingCopy,movingFit,movingShift,movingWrite,texActualSelectedFullStartupRawModeCount k K,allLanes,ingress⟩

/-- Literal fixed full-startup bank on the true selected physical
A and B. The preparatory 116 bank and all other startup rows are
the actual native factory used by measured startup 288. -/
def texActualR6SelectedStartupFullTableMaterial {a b r p g : Nat}
    (hg : 0<g) (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    Table (texActualR6SelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress).startupModes
      (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hd hret hs hinner
    (texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hd hret hs hinner) k K

def texActualR6SelectedStartupStopMaterial (blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress : Nat) :
    Fin (texActualR6SelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress).startupModes :=
  texActualSelectedFullStartupRawStop k K

/-- Before the actual allocatorStop producer, every row of the
real selected startup-full bank remains itself inside the literal
V=full→A-home→H→B composition. The old local insertion is exactly
the same embedding used by the actual sentinel producer. No
outgoing allocatorStop row or future completed home scan is used. -/
theorem texActualR6StartupFullLocalRowMaterial {a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b)
    (i : Fin W.startupModes) (other : i≠allocatorStop) (x : Fin a) (y : Fin b) :
    let row:=full i x y
    texActualR6StartupVMaterial W full allocatorStop oldA H B
      (texActualR6StartupSentinelProducerLocalMaterial W i) x y=
      ⟨texActualR6StartupSentinelProducerLocalMaterial W row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  let J:=phaseSpliceTable oldA H (1:Fin 2) (0:Fin 3)
  let homes:=phaseSpliceTable J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin (2+(4*(W.blocks+2)+16)+3))
  change phaseSpliceTable full homes allocatorStop 0
      (texActualR6StartupSentinelProducerLocalMaterial W i) x y=_
  let m:=(2+3)+(2+(4*(W.blocks+2)+16)+3)
  have lo : (phaseSpliceOldMode m i).val<W.startupModes := i.isLt
  have index : (⟨(phaseSpliceOldMode m i).val,lo⟩ : Fin W.startupModes)=i := Fin.ext rfl
  unfold texActualR6StartupSentinelProducerLocalMaterial
  unfold phaseSpliceTable
  rw [dite_eq_left lo]
  dsimp only
  rw [index,ite_eq_right other]
  rfl

end TwoTapes.Physical.Preparation
