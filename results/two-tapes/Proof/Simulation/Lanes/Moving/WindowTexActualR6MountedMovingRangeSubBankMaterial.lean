module
public import WindowTexActualR6MovingRangeSubMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Mount an actual measured local moving bank in its literal
fixed physical subrange. Exact previously verified outer coverage and
literal local physical rows preserve both raw tapes and heads
on every paid prefix; only actual producing-terminal retags
may leave this subrange. No extra terminal tick is added. -/
theorem texActualR6MountedMovingRangeSubBankMaterial {q Q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (bankIdx:Fin 23) (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val)
    (L : Table n a b) (exit : Fin n → Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (postRest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift : Fin (q+texActualR6CoreExtraMaterial W) → Fin Q) (S : Table Q a b) (zero : Fin Q)
    (nonzero : ∀ loc:Fin (texActualR6CoreRangeWidthMaterial W bankIdx.val),lift (texActualR6CoreModeMaterial q W bankIdx loc)≠zero)
    (covered : ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W bankIdx.val)) x y,
      let cm:=texActualR6CoreModeMaterial q W bankIdx loc
      let z:=texActualR6RangeExtraIndexMaterial W bankIdx loc
      let row:=postRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (localRows : ∀ (i:Fin n) x y,
      let z:=texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)
      let row:=L i x y
      postRest z x y=⟨texActualR6MovingRangeSubRetagMaterial q W bankIdx off room exit row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c : Configuration n a b) (paid : Nat)
    (early : ∀ t<paid,exit (run L c t).state=none) :
    let _mode:=fun i=>lift (texActualR6MovingRangeSubModeMaterial q W bankIdx off room i)
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W bankIdx off room exit i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) := by
  intro mode out seed
  have actualRows (i:Fin n)(x:Fin a)(y:Fin b):
      let row:=L i x y
      S (mode i) x y=⟨out row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩:=by
    intro row
    have h:=covered (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i) x y
    change S (mode i) x y=⟨lift (postRest (texActualR6RangeExtraIndexMaterial W bankIdx
      (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)) x y).state,
      (postRest (texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)) x y).writeA,
      (postRest (texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)) x y).writeB,
      (postRest (texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)) x y).moveA,
      (postRest (texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)) x y).moveB⟩ at h
    rw [localRows i x y] at h
    exact h
  have ordinary (t:Nat)(ht:t<paid):out (run L c t).state=mode (run L c t).state:=by
    unfold out mode texActualR6MovingRangeSubRetagMaterial
    rw [early t ht]
  have replay:=texActualMovingProducingRetagRunMaterial L S mode out c paid actualRows ordinary
  refine ⟨replay,?_⟩
  intro t ht
  rw [replay t ht.le]
  change out (run L c t).state≠zero
  rw [ordinary t ht]
  exact nonzero (texActualR6MovingRangeSubLocalMaterial W bankIdx off room (run L c t).state)

end TwoTapes.Physical.Preparation
