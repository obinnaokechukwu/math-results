module
public import WindowTexActualR6MovingPostCompleteLocalChronologyMaterial
public import WindowTexActualSelectedCompleteFixedMovingPostChainRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual local per-piece head visits are separate from
firstness and retained explicitly on the same measured piece. -/
def TexActualR6PostPieceVisitsMaterial {q a b k:Nat}
    {W:TexActualR6CoreWidthsMaterial}
    {width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C:TexActualR6MovingPostBanksMaterial k a b}
    (ownsA ownsB:Int→Prop) (p:TexActualR6PostMeasuredPieceMaterial (q:=q) W width C):Prop:=
  let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
  ∀ t≤p.paid,ownsA (run B.bank p.seed t).headA∧ownsB (run B.bank p.seed t).headB

theorem texActualR6PostFourPieceChainWithVisitsMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (base:Configuration 2 a b) (rPaid wPaid bPaid dPaid:Nat)
    (measured:TexActualR6PostFourMeasuredMaterial C base rPaid wPaid bPaid dPaid)
    (ownsA ownsB:Int→Prop)
    (rVisits:∀ t≤rPaid,ownsA (run C.countdown (texActualPostResetSeedMaterial base) t).headA∧ownsB (run C.countdown (texActualPostResetSeedMaterial base) t).headB)
    (wVisits:let reset:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      ∀ t≤wPaid,ownsA (run C.wall (texActualPostWallSeedMaterial reset) t).headA∧ownsB (run C.wall (texActualPostWallSeedMaterial reset) t).headB)
    (bVisits:let reset:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial reset) wPaid
      ∀ t≤bPaid,ownsA (run C.writeback (texActualPostWritebackSeedMaterial k wall) t).headA∧ownsB (run C.writeback (texActualPostWritebackSeedMaterial k wall) t).headB)
    (dVisits:let reset:=run C.countdown (texActualPostResetSeedMaterial base) rPaid
      let wall:=run C.wall (texActualPostWallSeedMaterial reset) wPaid
      let written:=run C.writeback (texActualPostWritebackSeedMaterial k wall) bPaid
      ∀ t≤dPaid,ownsA (run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headA∧ownsB (run C.decision (texActualPostDecisionSeedMaterial (k:=k) written) t).headB) :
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
      (∀ p∈ps,TexActualR6PostPieceVisitsMaterial ownsA ownsB p) ∧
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
  refine ⟨[r,w,bpiece,d],rfl,?_,?_,rChain⟩
  · change rPaid+(wPaid+(bPaid+(dPaid+0)))=rPaid+wPaid+bPaid+dPaid
    omega
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact rVisits
    · exact wVisits
    · exact bVisits
    · exact dVisits

theorem texActualR6PostAppendFailedReanchorWithVisitsMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (start:Configuration Q a b) (decided:Configuration 20 a b)
    (front:TexActualR6PostPieceChainMaterial lift ps start
      (texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided))
    (stop:decided.state=(15:Fin 20)) (paid:Nat) (A1 ALo:Int) (ownsA ownsB:Int→Prop)
    (frontVisits:∀ p∈ps,TexActualR6PostPieceVisitsMaterial ownsA ownsB p)
    (measured:ReadOnlyBankRun C.failedReanchor (phaseSpliceOldCfg 4 (phaseSpliceView (0:Fin 2) decided))
      paid (5:Fin 6) A1 ALo ownsA ownsB) :
    ∃ qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      qs.map (fun p=>p.id)=ps.map (fun p=>p.id)++[7] ∧
      texActualR6PostPieceSumMaterial qs=texActualR6PostPieceSumMaterial ps+paid ∧
      (∀ p∈qs,TexActualR6PostPieceVisitsMaterial ownsA ownsB p) ∧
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
  refine ⟨ps++[p],by rw [List.map_append]; rfl,?_,?_,texActualR6PostPieceChainAppendMaterial lift ps [p] _ _ _ front back⟩
  · exact texActualR6PostPieceSumAppendMaterial ps [p]
  · intro x mem
    rw [List.mem_append] at mem
    rcases mem with earlier|last
    · exact frontVisits x earlier
    · have eq:x=p:=List.mem_singleton.mp last
      subst x
      exact measured.2.2

/-- The actual last measured post decision gives the two-row home
entry; physical A/B tapes are unchanged by the native home run. -/
theorem texActualR6PostAppendLastHomeWithVisitsMaterial {q a b k Q : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C:TexActualR6MovingPostBanksMaterial k a b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (start:Configuration Q a b) (decided:Configuration 20 a b)
    (front:TexActualR6PostPieceChainMaterial lift ps start
      (texActualMovingRetagCfgMaterial (fun i:Fin 20=>lift (texActualR6PostOutputModeMaterial W width C 6 i)) decided))
    (stop:decided.state=(19:Fin 20)) (paid:Nat) (A1 Bp:Int) (ownsA ownsB:Int→Prop)
    (frontVisits:∀ p∈ps,TexActualR6PostPieceVisitsMaterial ownsA ownsB p)
    (measured:ReadOnlyBankRun C.lastHome (phaseSpliceView (0:Fin 2) decided)
      paid (1:Fin 2) A1 Bp ownsA ownsB) :
    ∃ qs:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C),
      qs.map (fun p=>p.id)=ps.map (fun p=>p.id)++[8] ∧
      texActualR6PostPieceSumMaterial qs=texActualR6PostPieceSumMaterial ps+paid ∧
      (∀ p∈qs,TexActualR6PostPieceVisitsMaterial ownsA ownsB p) ∧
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
  refine ⟨ps++[p],by rw [List.map_append]; rfl,?_,?_,texActualR6PostPieceChainAppendMaterial lift ps [p] _ _ _ front back⟩
  · exact texActualR6PostPieceSumAppendMaterial ps [p]
  · intro x mem
    rw [List.mem_append] at mem
    rcases mem with earlier|last
    · exact frontVisits x earlier
    · have eq:x=p:=List.mem_singleton.mp last
      subst x
      exact measured.2.2

theorem texActualR6PostPieceChainRunWithVisitsMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S : Table Q a b) (zero : Fin Q)
    (localRun : ∀ p : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C,
      run S (texActualR6PostPieceStartMaterial lift p) p.paid=texActualR6PostPieceEndMaterial lift p ∧
      ∀ t<p.paid,(run S (texActualR6PostPieceStartMaterial lift p) t).state≠zero)
    (ownsA ownsB:Int→Prop)
    (localVisits:∀ p : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C,TexActualR6PostPieceVisitsMaterial ownsA ownsB p →
      ∀ t≤p.paid,ownsA (run S (texActualR6PostPieceStartMaterial lift p) t).headA∧ownsB (run S (texActualR6PostPieceStartMaterial lift p) t).headB)
    (ps : List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (c d : Configuration Q a b) (chain : TexActualR6PostPieceChainMaterial lift ps c d)
    (visits:∀ p∈ps,TexActualR6PostPieceVisitsMaterial ownsA ownsB p)
    (entry:ownsA c.headA∧ownsB c.headB) :
    run S c (texActualR6PostPieceSumMaterial ps)=d ∧
      (∀ t<texActualR6PostPieceSumMaterial ps,(run S c t).state≠zero) ∧
      ∀ t≤texActualR6PostPieceSumMaterial ps,ownsA (run S c t).headA∧ownsB (run S c t).headB := by
  induction chain with
  | nil c =>
    refine ⟨rfl,?_,?_⟩
    · intro t ht
      change t<0 at ht
      omega
    · intro t ht
      have eq:t=0:=Nat.eq_zero_of_le_zero ht
      subst t
      exact entry
  | cons p ps c tail ih =>
    have first:=localRun p
    have here:=localVisits p (visits p (List.mem_cons_self))
    have nextEntry:ownsA (texActualR6PostPieceEndMaterial lift p).headA∧ownsB (texActualR6PostPieceEndMaterial lift p).headB:=by
      rw [←first.1]
      exact here p.paid le_rfl
    have later:=ih (fun x hx=>visits x (List.mem_cons_of_mem p hx)) nextEntry
    refine ⟨?_,?_,?_⟩
    · change run S (texActualR6PostPieceStartMaterial lift p) (p.paid+texActualR6PostPieceSumMaterial ps)=c
      rw [texActualMovingRunAddMaterial,first.1]
      exact later.1
    · intro t ht
      change t<p.paid+texActualR6PostPieceSumMaterial ps at ht
      by_cases before:t<p.paid
      · exact first.2 t before
      · have add:p.paid+(t-p.paid)=t:=by omega
        have cut:t-p.paid<texActualR6PostPieceSumMaterial ps:=by omega
        rw [←add,texActualMovingRunAddMaterial,first.1]
        exact later.2.1 _ cut
    · intro t ht
      by_cases before:t≤p.paid
      · exact here t before
      · change t≤p.paid+texActualR6PostPieceSumMaterial ps at ht
        have add:p.paid+(t-p.paid)=t:=by omega
        have cut:t-p.paid≤texActualR6PostPieceSumMaterial ps:=by omega
        rw [←add,texActualMovingRunAddMaterial,first.1]
        exact later.2.2 _ cut

end TwoTapes.Physical.Preparation
