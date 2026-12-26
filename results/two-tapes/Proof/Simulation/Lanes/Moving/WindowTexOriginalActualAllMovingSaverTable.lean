module
public import WindowTexOriginalActualMovingSaverLane
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingSaverLaneTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (lo hi : Fin (TexActualSuccessShiftA p a)→Bool) (filler : Fin g) :
    Table 14 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let first:=signedRulerSweepPair lo hi .right .stay true false
  let one:=signedRulerDriveTable (fun (_:Fin (TexActualSuccessShiftA p a))=>true) .stay .right true
  let inlet:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
  let marker:=texOriginalActualSavedLeftRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg true
  let raw:=texOriginalSaveIncomingLaneTable hp hd hh hr E lane
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).1)
      (fun w=>(texEpochIncomingSlotDatum hp E w lane).2) hi filler
  let writer:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
  let follow:=phaseSpliceTable marker writer (1:Fin 2) (0:Fin 2)
  let saver:=phaseSpliceTable inlet follow (5:Fin 6) (0:Fin 4)
  let aHome:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo .left .stay false
  let bHome:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
  let firstHome:=phaseSpliceTable saver aHome (9:Fin 10) 0
  phaseSpliceTable firstHome bHome (11:Fin 12) 0

def texOriginalActualAllMovingSaverCount (k : Nat) : Nat := 14*(k-1+1)
def texOriginalActualAllMovingSaverStop (k : Nat) : Fin (texOriginalActualAllMovingSaverCount k) :=
  phaseSpliceNewMode (14*(k-1)) (13:Fin 14)

def texOriginalActualAllMovingSaverTable {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (lo hi : Fin (TexActualSuccessShiftA p a)→Bool) (filler : Fin g) :
    Table (texOriginalActualAllMovingSaverCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texActualFixedLanePrefixTableMaterial (fun j : Fin k=>texOriginalActualMovingSaverLaneTable hp hd hh hr hg D E j lo hi filler)
    13 13 0 (k-1) (by omega)

end TwoTapes.Physical.Preparation
