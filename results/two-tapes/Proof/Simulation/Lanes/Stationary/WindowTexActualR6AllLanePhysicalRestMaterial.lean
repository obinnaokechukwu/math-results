module
public import WindowTexActualR6MovingPrefixStaticMaterial
public import WindowTexActualR6MovingRangeSubMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual complete bank can be installed under existing
first-lane proper-prefix overrides. Every selected later-lane
row is the literal measured local bank row, and the final
producing row alone retags to the real current range9 ready0
entry. No extra physical tick or inferred terminal successor. -/
def texActualR6AllLanePhysicalRestMaterial {q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (np : 0<n)
    (room : n≤W.epochAllLaneModes) (bank : Table n a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let stop : Fin n:=⟨n-1,by omega⟩
  texActualR6MovingRangeSubSuffixMaterial W (8:Fin 23) 0 (by change 0+n≤W.epochAllLaneModes; simpa only [Nat.zero_add] using room) bank
    (fun i=>if i=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) rest

theorem texActualR6AllLanePhysicalRestRowMaterial {q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (np : 0<n)
    (room : n≤W.epochAllLaneModes) (bank : Table n a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin n) (x : Fin a) (y : Fin b) :
    let r : 0+n≤texActualR6CoreRangeWidthMaterial W 8:=by change 0+n≤W.epochAllLaneModes; simpa only [Nat.zero_add] using room
    let z:=texActualR6RangeExtraIndexMaterial W (8:Fin 23) (texActualR6MovingRangeSubLocalMaterial W (8:Fin 23) 0 r i)
    let row:=bank i x y
    let stop : Fin n:=⟨n-1,by omega⟩
    texActualR6AllLanePhysicalRestMaterial W np room bank rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W (8:Fin 23) 0 r
        (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) row.state,
          row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro r z row stop
  exact texActualR6MovingRangeSubSuffixExactRowMaterial W (8:Fin 23) 0 r bank
    (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) rest i x y

theorem texActualR6AllLanePhysicalRestOutsideMaterial {q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (np : 0<n)
    (room : n≤W.epochAllLaneModes) (bank : Table n a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W 8∨texActualR6CoreOffsetMaterial W 8+n≤z.val) :
    texActualR6AllLanePhysicalRestMaterial W np room bank rest z x y=rest z x y := by
  let r : 0+n≤texActualR6CoreRangeWidthMaterial W 8:=by change 0+n≤W.epochAllLaneModes; simpa only [Nat.zero_add] using room
  let stop : Fin n:=⟨n-1,by omega⟩
  exact texActualR6MovingRangeSubSuffixOutsideMaterial W (8:Fin 23) 0 r bank
    (fun l=>if l=stop then some (texActualR6MovingFirstReadyModeMaterial q W) else none) rest z x y (by
      change z.val<texActualR6CoreOffsetMaterial W 8+0∨texActualR6CoreOffsetMaterial W 8+0+n≤z.val
      simpa only [Nat.add_zero] using outside)

end TwoTapes.Physical.Preparation
