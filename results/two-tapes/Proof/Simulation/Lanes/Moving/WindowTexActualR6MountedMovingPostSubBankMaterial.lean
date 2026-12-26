module
public import WindowTexActualR6MovingPostSubrangeMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Mount an actual measured local post bank in its literal
range13 subrange. Exact previously verified outer coverage and
literal local physical rows preserve both raw tapes and heads
on every paid prefix; only actual producing-terminal retags
may leave this subrange. No extra terminal tick is added. -/
theorem texActualR6MountedMovingPostSubBankMaterial {q Q n a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (off : Nat) (room : off+n≤W.movingWrite)
    (L : Table n a b) (exit : Fin n → Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (postRest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (lift : Fin (q+texActualR6CoreExtraMaterial W) → Fin Q) (S : Table Q a b) (zero : Fin Q)
    (nonzero : ∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 13),lift (texActualR6CoreModeMaterial q W 13 loc)≠zero)
    (covered : ∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 13)) x y,
      let cm:=texActualR6CoreModeMaterial q W 13 loc
      let z:=texActualR6RangeExtraIndexMaterial W 13 loc
      let row:=postRest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (localRows : ∀ (i:Fin n) x y,
      let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)
      let row:=L i x y
      postRest z x y=⟨texActualR6MovingPostSubRetagMaterial q W off room exit row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c : Configuration n a b) (paid : Nat)
    (early : ∀ t<paid,exit (run L c t).state=none) :
    let _mode:=fun i=>lift (texActualR6MovingPostSubModeMaterial q W off room i)
    let out:=fun i=>lift (texActualR6MovingPostSubRetagMaterial q W off room exit i)
    let seed:=texActualMovingRetagCfgMaterial out c
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L c t)) ∧
    (∀ t<paid,(run S seed t).state≠zero) := by
  intro mode out seed
  have actualRows (i:Fin n)(x:Fin a)(y:Fin b):
      let row:=L i x y
      S (mode i) x y=⟨out row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩:=by
    intro row
    have h:=covered (texActualR6MovingPostSubLocalMaterial W off room i) x y
    change S (mode i) x y=⟨lift (postRest (texActualR6RangeExtraIndexMaterial W 13
      (texActualR6MovingPostSubLocalMaterial W off room i)) x y).state,
      (postRest (texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)) x y).writeA,
      (postRest (texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)) x y).writeB,
      (postRest (texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)) x y).moveA,
      (postRest (texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)) x y).moveB⟩ at h
    rw [localRows i x y] at h
    exact h
  have ordinary (t:Nat)(ht:t<paid):out (run L c t).state=mode (run L c t).state:=by
    unfold out mode texActualR6MovingPostSubRetagMaterial
    rw [early t ht]
  have replay:=texActualMovingProducingRetagRunMaterial L S mode out c paid actualRows ordinary
  refine ⟨replay,?_⟩
  intro t ht
  rw [replay t ht.le]
  change out (run L c t).state≠zero
  rw [ordinary t ht]
  exact nonzero (texActualR6MovingPostSubLocalMaterial W off room (run L c t).state)

end TwoTapes.Physical.Preparation
