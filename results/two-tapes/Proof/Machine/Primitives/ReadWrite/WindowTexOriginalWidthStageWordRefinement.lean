module
public import WindowTexOriginalArithmeticWidthStageRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Independently named original width-stage physical row refinement.
The exact original seek/rightward paint and stationary terminal
rows are unchanged; only the selected width-word write is an
already-proved physical field operation. No historical fixed
width-wrapper identity is asserted. -/
def texOriginalWidthStageWordRefinement {a b : Nat}
    (shortLast headerLast : Fin b→Bool)
    (put : Fin a→Bool→Bool→Fin a) : Table 4 a b :=
  fun q x y =>
    if q=0 then ⟨if shortLast y then 1 else 0,x,y,.stay,.right⟩
    else if q=1 ∨ q=2 then
      let hi := headerLast y
      let lo := decide (q=1)
      ⟨if hi then 3 else 2,put x lo hi,y,
        if hi then .stay else .right,if hi then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Exact original native field specialization. -/
theorem texOriginalWidthStageWordRefinementNative {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=tag) U) :
    texOriginalWidthStageWordRefinement S.last (fun y=>U.last (U.keepB y))
      (texOriginalWidthStagePut ha)=texOriginalWidthStageTable ha S := rfl

theorem texOriginalWidthStageWordRefinementSeek {a b : Nat}
    (shortLast headerLast : Fin b→Bool) (put : Fin a→Bool→Bool→Fin a)
    (x : Fin a) (y : Fin b) :
    texOriginalWidthStageWordRefinement shortLast headerLast put 0 x y=
      ⟨if shortLast y then 1 else 0,x,y,.stay,.right⟩ := rfl

theorem texOriginalWidthStageWordRefinementPaint {a b : Nat}
    (shortLast headerLast : Fin b→Bool) (put : Fin a→Bool→Bool→Fin a)
    (q : Fin 4) (active : q=1 ∨ q=2) (x : Fin a) (y : Fin b) :
    let hi := headerLast y
    let lo := decide (q=1)
    texOriginalWidthStageWordRefinement shortLast headerLast put q x y=
      ⟨if hi then 3 else 2,put x lo hi,y,if hi then .stay else .right,
        if hi then .stay else .right⟩ := by
  intro hi lo
  have nz : q≠0 := by
    rcases active with h|h <;> rw [h] <;> decide
  unfold texOriginalWidthStageWordRefinement
  rw [ite_eq_right nz,ite_eq_left active]

theorem texOriginalWidthStageWordRefinementStop {a b : Nat}
    (shortLast headerLast : Fin b→Bool) (put : Fin a→Bool→Bool→Fin a)
    (x : Fin a) (y : Fin b) :
    texOriginalWidthStageWordRefinement shortLast headerLast put 3 x y=
      ⟨3,x,y,.stay,.stay⟩ := rfl

end TwoTapes.Physical.Preparation
