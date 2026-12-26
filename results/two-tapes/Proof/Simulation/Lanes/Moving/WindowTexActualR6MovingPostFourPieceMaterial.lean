module
public import WindowTexActualR6MovingPostPieceSeamMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original local bank launches. Retag changes only control;
the exact physical image is the immediately preceding actual run. -/
def texActualPostResetSeedMaterial {a b : Nat} (base:Configuration 2 a b) : Configuration 17 a b :=
  phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 base)))

def texActualPostWallSeedMaterial {a b : Nat} (mid:Configuration 17 a b) : Configuration 10 a b :=
  phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceView (0:Fin 2) mid))))

def texActualPostWritebackSeedMaterial {a b : Nat} (k:Nat) (mid:Configuration 10 a b) :
    Configuration (texActualR6MovingPostWritebackCountMaterial k) a b :=
  texActualFixedLanePrefixSeedMaterial (phaseSpliceView (⟨0,by omega⟩:Fin (k+116)) mid) (k-1)

def texActualPostDecisionSeedMaterial {a b k : Nat} (mid:Configuration (texActualR6MovingPostWritebackCountMaterial k) a b) :
    Configuration 20 a b :=
  phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 (phaseSpliceView (0:Fin 2) mid))

/-- All four local paid image seeds, with no assumed future chart.
These are literally the previously measured run endpoints. -/
structure TexActualR6PostFourMeasuredMaterial {a b k : Nat}
    (C:TexActualR6MovingPostBanksMaterial k a b) (base:Configuration 2 a b)
    (rPaid wPaid bPaid dPaid:Nat) : Prop where
  resetFirst : ∀ t<rPaid,(run C.countdown (texActualPostResetSeedMaterial base) t).state.val≠15
  resetStop : (run C.countdown (texActualPostResetSeedMaterial base) rPaid).state=(15:Fin 17)
  wallFirst : let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    ∀ t<wPaid,(run C.wall (texActualPostWallSeedMaterial mid) t).state.val≠9
  wallStop : let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    (run C.wall (texActualPostWallSeedMaterial mid) wPaid).state=(9:Fin 10)
  writebackFirst : let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
    ∀ t<bPaid,let i:=(run C.writeback (texActualPostWritebackSeedMaterial k wall) t).state
      i.val+2≠texActualR6MovingPostWritebackCountMaterial k ∧ i.val+1≠texActualR6MovingPostWritebackCountMaterial k
  writebackStop : let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
    let i:=(run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid).state
    i.val+2=texActualR6MovingPostWritebackCountMaterial k ∨ i.val+1=texActualR6MovingPostWritebackCountMaterial k
  decisionFirst : let mid:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    let wall:=run C.wall (texActualPostWallSeedMaterial mid) wPaid
    let written:=run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
    ∀ t<dPaid,let i:=(run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).state
      i.val≠15 ∧ i.val≠19

/-- Exact four-piece physical chronology before selecting the
ordinary/last route. The four measured first-hit facts are direct
results of the actual reset17, wall10, all-lane writeback and
decision20 lemmas, not a full fixed-program premise. -/
theorem texActualR6PostFourPieceChainMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (base:Configuration 2 a b) (rPaid wPaid bPaid dPaid:Nat)
    (measured:TexActualR6PostFourMeasuredMaterial C base rPaid wPaid bPaid dPaid) :
    let rs:=texActualPostResetSeedMaterial base
    let reset:=run C.countdown rs rPaid
    let ws:=texActualPostWallSeedMaterial reset
    let wall:=run C.wall ws wPaid
    let bs:=texActualPostWritebackSeedMaterial k wall
    let written:=run C.writeback bs bPaid
    let ds:=texActualPostDecisionSeedMaterial (k:=k) written
    let decided:=run C.decision ds dPaid
    ∃ ps : List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      ps.map (fun p=>p.id)=[3,4,5,6] ∧
      texActualR6PostPieceSumMaterial ps=rPaid+wPaid+bPaid+dPaid ∧
      TexActualR6PostPieceChainMaterial lift ps
        (texActualMovingRetagCfgMaterial (fun i:Fin 17=>lift (texActualR6PostOutputModeMaterial W width C 3 i)) rs)
        (texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided) := by
  intro rs reset ws wall bs written ds decided
  let r:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 3 rs rPaid measured.resetFirst
  let w:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 4 ws wPaid measured.wallFirst
  let bpiece:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 5 bs bPaid measured.writebackFirst
  let d:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 6 ds dPaid measured.decisionFirst
  have rMode:texActualR6PostOutputModeMaterial (q:=q) W width C 3 reset.state=
      texActualR6PostOutputModeMaterial (q:=q) W width C 4 ws.state:=by
    have stop:reset.state=(15:Fin 17):=measured.resetStop
    have entry:ws.state=(0:Fin 10):=rfl
    exact (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 3) stop).trans
      ((texActualR6PostCountdownWallSeamModeMaterial W width C).trans
        (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 4) entry).symm)
  have rwSeam:texActualR6PostPieceEndMaterial lift r=texActualR6PostPieceStartMaterial lift w:=
    texActualR6PostPieceSeamMaterial lift r w rMode ⟨rfl,rfl,rfl,rfl⟩
  have bsFields:=texActualMovingLaneSeedFieldsMaterial (phaseSpliceView (⟨0,by omega⟩:Fin (k+116)) wall) (k-1)
  have bEntry:bs.state.val=0:=bsFields.1
  have wMode:texActualR6PostOutputModeMaterial (q:=q) W width C 4 wall.state=
      texActualR6PostOutputModeMaterial (q:=q) W width C 5 bs.state:=by
    have stop:wall.state=(9:Fin 10):=measured.wallStop
    have entry:bs.state=⟨0,by change 0<(k+116)*(k-1+1); exact Nat.mul_pos (by omega) (by omega)⟩:=Fin.ext bEntry
    exact (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 4) stop).trans
      ((texActualR6PostWallWritebackSeamModeMaterial W width C).trans
        (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 5) entry).symm)
  have wbSeam:texActualR6PostPieceEndMaterial lift w=texActualR6PostPieceStartMaterial lift bpiece:=
    texActualR6PostPieceSeamMaterial lift w bpiece wMode
      ⟨bsFields.2.1.symm,bsFields.2.2.1.symm,bsFields.2.2.2.1.symm,bsFields.2.2.2.2.symm⟩
  have bMode:texActualR6PostOutputModeMaterial (q:=q) W width C 5 written.state=
      texActualR6PostOutputModeMaterial (q:=q) W width C 6 ds.state:=by
    have entry:ds.state=(0:Fin 20):=rfl
    exact (texActualR6PostWritebackDecisionSeamModeMaterial W width C written.state measured.writebackStop).trans
      (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 6) entry).symm
  have bdSeam:texActualR6PostPieceEndMaterial lift bpiece=texActualR6PostPieceStartMaterial lift d:=
    texActualR6PostPieceSeamMaterial lift bpiece d bMode ⟨rfl,rfl,rfl,rfl⟩
  let finish:=texActualR6PostPieceEndMaterial lift d
  have dChain:TexActualR6PostPieceChainMaterial lift [d] (texActualR6PostPieceStartMaterial lift d) finish:=
    .cons d [] finish (.nil finish)
  have bChain:=texActualR6PostPieceChainConsSeamMaterial lift bpiece d [] finish bdSeam dChain
  have wChain:=texActualR6PostPieceChainConsSeamMaterial lift w bpiece [d] finish wbSeam bChain
  have rChain:=texActualR6PostPieceChainConsSeamMaterial lift r w [bpiece,d] finish rwSeam wChain
  refine ⟨[r,w,bpiece,d],rfl,?_,rChain⟩
  change rPaid+(wPaid+(bPaid+(dPaid+0)))=rPaid+wPaid+bPaid+dPaid
  omega

end TwoTapes.Physical.Preparation
