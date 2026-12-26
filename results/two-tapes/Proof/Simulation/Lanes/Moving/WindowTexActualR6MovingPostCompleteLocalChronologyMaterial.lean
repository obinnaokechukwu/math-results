module
public import WindowTexActualR6MovingPostFourPieceMaterial
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6MovingPostFourNativeMaterial
public import WindowTexActualMovingPostHomesAfterDecisionMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact chain concatenation preserves the physical seam and sums
the real paid clocks; no machine transition is inserted. -/
theorem texActualR6PostPieceChainAppendMaterial {q a b k Q : Nat}
    {W:TexActualR6CoreWidthsMaterial}
    {width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C:TexActualR6MovingPostBanksMaterial k a b}
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (ps qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (c d e:Configuration Q a b)
    (front:TexActualR6PostPieceChainMaterial lift ps c d)
    (back:TexActualR6PostPieceChainMaterial lift qs d e) :
    TexActualR6PostPieceChainMaterial lift (ps++qs) c e := by
  induction front with
  | nil c => exact back
  | cons p ps d tail ih =>
    exact .cons p (ps++qs) e (ih back)

theorem texActualR6PostPieceSumAppendMaterial {q a b k : Nat}
    {W:TexActualR6CoreWidthsMaterial}
    {width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C:TexActualR6MovingPostBanksMaterial k a b}
    (ps qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)) :
    texActualR6PostPieceSumMaterial (ps++qs)=texActualR6PostPieceSumMaterial ps+texActualR6PostPieceSumMaterial qs := by
  induction ps with
  | nil => simp [texActualR6PostPieceSumMaterial]
  | cons p ps ih =>
    change p.paid+texActualR6PostPieceSumMaterial (ps++qs)=(p.paid+texActualR6PostPieceSumMaterial ps)+texActualR6PostPieceSumMaterial qs
    rw [ih,Nat.add_assoc]

/-- The actual ordinary measured post decision gives the six-row
reanchor entry on the producing tick. The true native read-only
bank result supplies firstness and its physical endpoint. -/
theorem texActualR6PostAppendFailedReanchorMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (start:Configuration Q a b) (decided:Configuration 20 a b)
    (front:TexActualR6PostPieceChainMaterial lift ps start
      (texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided))
    (stop:decided.state=(15:Fin 20)) (paid:Nat) (A1 ALo:Int) (ownsA ownsB:Int→Prop)
    (measured:ReadOnlyBankRun C.failedReanchor (phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided))
      paid (5:Fin 6) A1 ALo ownsA ownsB) :
    ∃ qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      qs.map (fun p=>p.id)=ps.map (fun p=>p.id)++[7] ∧
      texActualR6PostPieceSumMaterial qs=texActualR6PostPieceSumMaterial ps+paid ∧
      TexActualR6PostPieceChainMaterial lift qs start
        (⟨lift (texActualR6MovingFailedClearModeMaterial q W),decided.tapeA,decided.tapeB,A1,ALo⟩:Configuration Q a b) := by
  let seed:=phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided)
  let p:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 7 seed paid
    (fun t ht h=>measured.1 t ht (Fin.ext h))
  have mode:texActualR6PostOutputModeMaterial (q:=q) W width C 6 decided.state=
    texActualR6PostOutputModeMaterial (q:=q) W width C 7 seed.state:=
    (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 6) stop).trans
      (texActualR6PostDecisionFailedReanchorSeamModeMaterial W width C)
  have seam:texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided=
      texActualR6PostPieceStartMaterial lift p:=by
    change (⟨lift (texActualR6PostOutputModeMaterial W width C 6 decided.state),decided.tapeA,decided.tapeB,decided.headA,decided.headB⟩:Configuration Q a b)=
      ⟨lift (texActualR6PostOutputModeMaterial W width C 7 seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
    rw [mode]
    rfl
  have endEq:texActualR6PostPieceEndMaterial lift p=
      (⟨lift (texActualR6MovingFailedClearModeMaterial q W),decided.tapeA,decided.tapeB,A1,ALo⟩:Configuration Q a b):=by
    change texActualMovingRetagCfgMaterial (fun i:Fin 6=>lift (texActualR6PostOutputModeMaterial W width C 7 i)) (run C.failedReanchor seed paid)=_
    exact (congrArg (texActualMovingRetagCfgMaterial (fun i:Fin 6=>lift (texActualR6PostOutputModeMaterial W width C 7 i))) measured.2.1).trans
      (congrArg (fun mode=>(⟨lift mode,decided.tapeA,decided.tapeB,A1,ALo⟩:Configuration Q a b)) (texActualR6PostFailedReanchorExitModeMaterial W width C))
  have back:TexActualR6PostPieceChainMaterial lift [p] (texActualR6PostPieceStartMaterial lift p) (texActualR6PostPieceEndMaterial lift p):=
    .cons p [] _ (.nil _)
  rw [←seam,endEq] at back
  refine ⟨ps++[p],by rw [List.map_append]; rfl,?_,texActualR6PostPieceChainAppendMaterial lift ps [p] _ _ _ front back⟩
  exact texActualR6PostPieceSumAppendMaterial ps [p]

/-- The actual last measured post decision gives the two-row home
entry; physical A/B tapes are unchanged by the native home run. -/
theorem texActualR6PostAppendLastHomeMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (start:Configuration Q a b) (decided:Configuration 20 a b)
    (front:TexActualR6PostPieceChainMaterial lift ps start
      (texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided))
    (stop:decided.state=(19:Fin 20)) (paid:Nat) (A1 Bp:Int) (ownsA ownsB:Int→Prop)
    (measured:ReadOnlyBankRun C.lastHome (phaseSpliceView (0:Fin 2) decided)
      paid (1:Fin 2) A1 Bp ownsA ownsB) :
    ∃ qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      qs.map (fun p=>p.id)=ps.map (fun p=>p.id)++[8] ∧
      texActualR6PostPieceSumMaterial qs=texActualR6PostPieceSumMaterial ps+paid ∧
      TexActualR6PostPieceChainMaterial lift qs start
        (⟨lift (texActualR6ReturnedModeMaterial q W),decided.tapeA,decided.tapeB,A1,Bp⟩:Configuration Q a b) := by
  let seed:=phaseSpliceView (0:Fin 2) decided
  let p:=texActualR6PostPieceOfFirstnessMaterial (q:=q) W width C 8 seed paid
    (fun t ht h=>measured.1 t ht (Fin.ext h))
  have mode:texActualR6PostOutputModeMaterial (q:=q) W width C 6 decided.state=
    texActualR6PostOutputModeMaterial (q:=q) W width C 8 seed.state:=
    (congrArg (texActualR6PostOutputModeMaterial (q:=q) W width C 6) stop).trans
      (texActualR6PostDecisionLastHomeSeamModeMaterial W width C)
  have seam:texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided=
      texActualR6PostPieceStartMaterial lift p:=by
    change (⟨lift (texActualR6PostOutputModeMaterial W width C 6 decided.state),decided.tapeA,decided.tapeB,decided.headA,decided.headB⟩:Configuration Q a b)=
      ⟨lift (texActualR6PostOutputModeMaterial W width C 8 seed.state),seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
    rw [mode]
    rfl
  have endEq:texActualR6PostPieceEndMaterial lift p=
      (⟨lift (texActualR6ReturnedModeMaterial q W),decided.tapeA,decided.tapeB,A1,Bp⟩:Configuration Q a b):=by
    change texActualMovingRetagCfgMaterial (fun i:Fin 2=>lift (texActualR6PostOutputModeMaterial W width C 8 i)) (run C.lastHome seed paid)=_
    exact (congrArg (texActualMovingRetagCfgMaterial (fun i:Fin 2=>lift (texActualR6PostOutputModeMaterial W width C 8 i))) measured.2.1).trans
      (congrArg (fun mode=>(⟨lift mode,decided.tapeA,decided.tapeB,A1,Bp⟩:Configuration Q a b)) (texActualR6PostLastHomeExitModeMaterial W width C))
  have back:TexActualR6PostPieceChainMaterial lift [p] (texActualR6PostPieceStartMaterial lift p) (texActualR6PostPieceEndMaterial lift p):=
    .cons p [] _ (.nil _)
  rw [←seam,endEq] at back
  refine ⟨ps++[p],by rw [List.map_append]; rfl,?_,texActualR6PostPieceChainAppendMaterial lift ps [p] _ _ _ front back⟩
  exact texActualR6PostPieceSumAppendMaterial ps [p]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact complete post chronology after the physical failed/last
flag arrives at countdown entry. The terminal choice is the real
measured decision; the four intermediate charts are the exact
literal local runs, not separately supplied future configurations. -/
theorem texActualR6PostCompleteLocalChronologyMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (base:Configuration 2 a b) (rPaid wPaid bPaid dPaid fPaid hPaid:Nat)
    (A1 ALo Bp:Int) (j u:Nat) (ownsA ownsB:Int→Prop)
    (measured:TexActualR6PostFourMeasuredMaterial C base rPaid wPaid bPaid dPaid)
    (homes:let reset:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial reset) wPaid
      let written:=run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
      let decided:=run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) dPaid
      (decided.state=(15:Fin 20) ∧ j+1≠2^u ∧
        ReadOnlyBankRun C.failedReanchor (phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided)) fPaid
          (5:Fin 6) A1 ALo ownsA ownsB) ∨
      (decided.state=(19:Fin 20) ∧ j+1=2^u ∧
        ReadOnlyBankRun C.lastHome (phaseSpliceView (0:Fin 2) decided) hPaid
          (1:Fin 2) A1 Bp ownsA ownsB)) :
    let reset:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
    let wall:=run C.wall (texActualPostWallSeedMaterial reset) wPaid
    let written:=run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
    let decided:=run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) dPaid
    let start:=texActualMovingRetagCfgMaterial (fun i:Fin 17=>lift (texActualR6PostOutputModeMaterial W width C 3 i))
      (texActualPostResetSeedMaterial base)
    (j+1≠2^u ∧ ∃ ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      ps.map (fun p=>p.id)=[3,4,5,6,7] ∧
      texActualR6PostPieceSumMaterial ps=rPaid+wPaid+bPaid+dPaid+fPaid ∧
      TexActualR6PostPieceChainMaterial lift ps start
        (⟨lift (texActualR6MovingFailedClearModeMaterial q W),decided.tapeA,decided.tapeB,A1,ALo⟩:Configuration Q a b)) ∨
    (j+1=2^u ∧ ∃ ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      ps.map (fun p=>p.id)=[3,4,5,6,8] ∧
      texActualR6PostPieceSumMaterial ps=rPaid+wPaid+bPaid+dPaid+hPaid ∧
      TexActualR6PostPieceChainMaterial lift ps start
        (⟨lift (texActualR6ReturnedModeMaterial q W),decided.tapeA,decided.tapeB,A1,Bp⟩:Configuration Q a b)) := by
  intro reset wall written decided start
  obtain ⟨ps,ids,bill,front⟩:=texActualR6PostFourPieceChainMaterial W width C lift base rPaid wPaid bPaid dPaid measured
  rcases homes with ⟨state,notLast,home⟩|⟨state,last,home⟩
  · left
    refine ⟨notLast,?_⟩
    obtain ⟨qs,qids,qbill,whole⟩:=texActualR6PostAppendFailedReanchorMaterial W width C lift ps start decided front
      state fPaid A1 ALo ownsA ownsB home
    refine ⟨qs,?_,?_,whole⟩
    · rw [qids,ids]
      rfl
    · rw [qbill,bill]
  · right
    refine ⟨last,?_⟩
    obtain ⟨qs,qids,qbill,whole⟩:=texActualR6PostAppendLastHomeMaterial W width C lift ps start decided front
      state hPaid A1 Bp ownsA ownsB home
    refine ⟨qs,?_,?_,whole⟩
    · rw [qids,ids]
      rfl
    · rw [qbill,bill]

end TwoTapes.Physical.Preparation
