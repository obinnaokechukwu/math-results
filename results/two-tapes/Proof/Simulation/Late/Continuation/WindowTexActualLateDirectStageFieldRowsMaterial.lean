module
public import WindowTexActualDirectSuffixThreePredicateLaneCycleMaterial
public import WindowTexOriginalFailedDirectSerialActualLaneRun
public import WindowTexOriginalDirectEndpointReservedA
public import WindowTexActualR6LateDirectStageTableMaterial
public import WindowTexActualLateRangeThreeRepaintRowCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every literal phase of the selected compact eleven-row stage lane
echoes B and preserves an arbitrary A observer held by its sole
actual copy row. The source scans, rewinds and header return are
read-only, not inferred from the endpoint. -/
theorem texActualLateDirectStageCompactLaneRowsMaterial {a b:Nat} {α:Type}
    (marked:Fin b→Bool) (shortLo shortHi slotLo:Fin a→Bool)
    (copy:Table 2 a b) (home headerLast:Fin b→Bool)
    (obs:Fin a→α) (copyHeld:∀ x y,obs (copy 0 x y).writeA=obs x ∧ (copy 0 x y).writeB=y) :
    ∀ q x y,obs (texActualDirectSuffixThreePredicateLaneCycleTable marked shortLo shortHi slotLo copy home headerLast q x y).writeA=obs x ∧
      (texActualDirectSuffixThreePredicateLaneCycleTable marked shortLo shortHi slotLo copy home headerLast q x y).writeB=y := by
  have sourceEcho (q:Fin 5)(x:Fin a)(y:Fin b):
      (texStationarySourceLeftTable shortLo shortHi q x y).writeA=x ∧
      (texStationarySourceLeftTable shortLo shortHi q x y).writeB=y := by
    unfold texStationarySourceLeftTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · split
      · split <;> exact ⟨rfl,rfl⟩
      · split
        · split <;> exact ⟨rfl,rfl⟩
        · split
          · split <;> exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩
  have inletEcho (q:Fin 3)(x:Fin a)(y:Fin b):
      (texDirectSuffixStationaryInletTable home headerLast q x y).writeA=x ∧
      (texDirectSuffixStationaryInletTable home headerLast q x y).writeB=y := by
    unfold texDirectSuffixStationaryInletTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · change (unaryBHeaderExitTable headerLast (0:Fin 2) x y).writeA=x ∧
          (unaryBHeaderExitTable headerLast (0:Fin 2) x y).writeB=y
        exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
  intro q x y
  unfold texActualDirectSuffixThreePredicateLaneCycleTable
  split
  · change obs (texActualRestoredMarkSourceTable marked shortLo shortHi _ x y).writeA=obs x ∧
      (texActualRestoredMarkSourceTable marked shortLo shortHi _ x y).writeB=y
    unfold texActualRestoredMarkSourceTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · change obs (texStationarySourceLeftTable shortLo shortHi _ x y).writeA=obs x ∧
        (texStationarySourceLeftTable shortLo shortHi _ x y).writeB=y
      have held (q:Fin 5) : obs (texStationarySourceLeftTable shortLo shortHi q x y).writeA=obs x ∧
          (texStationarySourceLeftTable shortLo shortHi q x y).writeB=y :=
        ⟨congrArg obs (sourceEcho q x y).1,(sourceEcho q x y).2⟩
      exact held _
  · split
    · exact copyHeld x y
    · split
      · exact ⟨rfl,rfl⟩
      · split
        · change obs (texDirectSuffixStationaryInletTable home headerLast _ x y).writeA=obs x ∧
            (texDirectSuffixStationaryInletTable home headerLast _ x y).writeB=y
          have held (q:Fin 3) : obs (texDirectSuffixStationaryInletTable home headerLast q x y).writeA=obs x ∧
              (texDirectSuffixStationaryInletTable home headerLast q x y).writeB=y :=
            ⟨congrArg obs (inletEcho q x y).1,(inletEcho q x y).2⟩
          exact held _
        · exact ⟨rfl,rfl⟩

/-- The original literal serial controller changes only the finite
mode to the next lane; it carries the same writes. -/
theorem texActualLateDirectStageCompactSerialRowsMaterial {a b k:Nat} {α:Type}
    (lane:Fin k→Table 11 a b) (obs:Fin a→α)
    (held:∀ j q x y,obs (lane j q x y).writeA=obs x ∧ (lane j q x y).writeB=y) :
    ∀ q x y,obs (texOriginalFailedDirectSerialTable lane q x y).writeA=obs x ∧
      (texOriginalFailedDirectSerialTable lane q x y).writeB=y := by
  intro q x y
  unfold texOriginalFailedDirectSerialTable
  split
  · exact held _ _ _ _
  · exact ⟨rfl,rfl⟩

/-- The real selected original native copy row changes only its
selected datum, preserving the complete old tagged A word. -/
theorem texActualLateDirectStageSelectedCompactCopyRowsMaterial {p b h k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k)
    (x:Fin (TexOriginalDirectEndpointA (2*(p*h)))) (y:Fin (TexOriginalSharedFrameB p b)) :
    let row:=texOriginalDirectEndpointSelectedStageTable hp hd hh hr E lane 0 x y
    stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld row.writeA)=stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x) ∧
    row.writeB=y := by
  intro row
  have real:=texOriginalDirectEndpointSelectedStageRow hp hd hh hr E lane x y
  refine ⟨?_,real.2.1⟩
  rw [real.2.2.2.1]
  exact (stationaryTaggedSlotPutFields hp _ _ _).1

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The fixed physical view and outer guide lift carry precisely the
old compact A observer. Every actual compact B echo remains a whole
physical B echo, including the untouched outer guide. -/
theorem texActualLateDirectStageViewRowsMaterial {n a v b r:Nat} {α:Type}
    (gr:0<r) (view:Fin a≃Fin v) (T:Table n v b)
    (obs:Fin a→α) (compact:Fin v→α)
    (factor:∀ x,compact (view x)=obs x)
    (held:∀ q x y,compact (T q x y).writeA=compact x ∧ (T q x y).writeB=y) :
    let lifted:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view T)
    ∀ q x y,obs (lifted q x y).writeA=obs x ∧ (lifted q x y).writeB=y := by
  intro lifted q x y
  have row:=held q (view x) (stationarySlotOld gr y)
  change obs (view.symm (T q (view x) (stationarySlotOld gr y)).writeA)=obs x ∧
    stationarySlotWord (stationarySlotPayload gr y) (T q (view x) (stationarySlotOld gr y)).writeB=y
  constructor
  · rw [←factor,Equiv.apply_symm_apply,row.1,factor]
  · rw [row.2]
    exact (texEpochActualSlotSplit gr).symm_apply_apply y

/-- Complete actual late range2 staging row custody. The only writes
are the real external A edge and the selected carried lane's data.
Both preserve the compact old A observer; every B write echoes. -/
theorem texActualLateDirectStageFieldRowsMaterial {p h b k g r ar:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (E:Fin p≃TexOriginalLogicalRecord k g) (kp:0<k) (gr:0<r)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) ar)
    (shortLoB shortHiB:Fin ar→Bool) (shortLo shortHi slotLo:Fin (2*TexChildHeaderAlphabet h)→Bool)
    (home headerLast:Fin (TexOriginalSharedFrameB p b)→Bool) :
    let T:=texActualR6LateDirectStageTableMaterial hp hd hh hr E kp gr F shortLoB shortHiB shortLo shortHi slotLo home headerLast
    let obs:=fun w:Fin (2*TexOriginalDirectDonorA p h)=>
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
    ∀ q x y,obs (T q x y).writeA=obs x ∧ (T q x y).writeB=y := by
  intro T obs
  let A:=2*TexOriginalDirectDonorA p h
  let B:=r*TexOriginalSharedFrameB p b
  let clear:=fun w:Fin A=>stationarySlotWord (0:Fin 2) (stationarySlotOld (by decide : 0<2) w)
  let mark:=fun w:Fin A=>stationarySlotWord (1:Fin 2) (stationarySlotOld (by decide : 0<2) w)
  have putHeld (edge:Fin 2)(w:Fin A):obs (stationarySlotWord edge (stationarySlotOld (by decide : 0<2) w))=obs w := by
    unfold obs
    rw [stationarySlotOld_word]
  have seek : ∀ (q:Fin 2) (x:Fin A) (y:Fin B),
      obs (texOriginalSiblingCounterHighSeek F.hi q x y).writeA=obs x ∧
      id (texOriginalSiblingCounterHighSeek F.hi q x y).writeB=id y := by
    intro q x y
    unfold texOriginalSiblingCounterHighSeek
    split <;> exact ⟨rfl,rfl⟩
  have nav (lo hi:Fin B→Bool):∀ (q:Fin 5) (x:Fin A) (y:Fin B),
      obs (texSlotKNavTable 4 (fun x _ _=>clear x) lo hi q x y).writeA=obs x ∧
      id (texSlotKNavTable 4 (fun x _ _=>clear x) lo hi q x y).writeB=id y :=
    texActualLateNavPaintRowCustodyMaterial 4 _ lo hi obs (fun x _ _=>putHeld 0 x)
  have finish : ∀ (q:Fin 3) (x:Fin A) (y:Fin B),
      obs (texOriginalDirectFinishFreshRecordHigh mark q x y).writeA=obs x ∧
      id (texOriginalDirectFinishFreshRecordHigh mark q x y).writeB=id y := by
    intro q x y
    unfold texOriginalDirectFinishFreshRecordHigh
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨putHeld 1 x,rfl⟩
      · exact ⟨rfl,rfl⟩
  have rewind (low:Fin A→Bool):∀ (q:Fin 2) x (y:Fin B),
      obs (texOriginalWritebackParkedALeftTable low q x y).writeA=obs x ∧
      id (texOriginalWritebackParkedALeftTable low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have parent (home last:Fin B→Bool):∀ (q:Fin 3) (x:Fin A) (y:Fin B),
      obs (texDirectSuffixStationaryInletTable home last q x y).writeA=obs x ∧
      id (texDirectSuffixStationaryInletTable home last q x y).writeB=id y := by
    intro q x y
    unfold texDirectSuffixStationaryInletTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · change obs (unaryBHeaderExitTable last (0:Fin 2) x y).writeA=obs x ∧
          id (unaryBHeaderExitTable last (0:Fin 2) x y).writeB=id y
        exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let compact:=fun w:Fin (TexOriginalDirectEndpointA (2*(p*(2*TexChildHeaderAlphabet h))))=>
    stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld w)
  have factor (x:Fin A):compact (view x)=obs x := by
    change stationaryTaggedSlotOld hp (stationarySlotOld (by decide : 0<2) (view x))=obs x
    unfold view texOriginalDirectActualAFieldOrder
    simp only [Equiv.coe_fn_mk,stationarySlotOld_word]
    rfl
  let lane:=fun j:Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
    (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
    (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
    (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
  have serial : ∀ q x y,compact (texOriginalFailedDirectSerialTable lane q x y).writeA=compact x ∧
      (texOriginalFailedDirectSerialTable lane q x y).writeB=y := by
    apply texActualLateDirectStageCompactSerialRowsMaterial lane compact
    intro j
    exact texActualLateDirectStageCompactLaneRowsMaterial _ _ _ _ _ _ _ compact
      (texActualLateDirectStageSelectedCompactCopyRowsMaterial hp hd hh hr E j)
  have bank:=texActualLateDirectStageViewRowsMaterial gr view (texOriginalFailedDirectSerialTable lane) obs compact factor serial
  unfold T texActualR6LateDirectStageTableMaterial
  apply texActualLateBranchSpliceWriteCustodyMaterial (n:=15) (m:=11*k+1) _ _ _ _ obs id
  · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=10) (m:=5) _ _ _ _ obs id
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=8) _ _ _ _ obs id
      · exact seek
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=5) (m:=3) _ _ _ _ obs id (nav _ _) finish
    · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=3) _ _ _ _ obs id (rewind _) (parent _ _)
  · exact bank

end TwoTapes.Physical.Preparation
