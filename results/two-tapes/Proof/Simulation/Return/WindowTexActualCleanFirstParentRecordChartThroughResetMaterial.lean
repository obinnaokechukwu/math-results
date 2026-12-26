module
public import WindowTexActualFirstIngressChildRecordColumnsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The whole original parent record lies strictly below the first
child's saved-code cell. Its actual startup column chart is preserved
by the measured clean stage's raw B custody, the actual first deposit
exterior, the actual global child retag, and the actual strict
child/reset exterior. Thus the old parent center and data still
occupy the original coordinates at range six, before physical
writeback. No logical data or head mark is inferred from a temporary
mirror or from the returned child's distinct record. -/
theorem texActualCleanFirstParentRecordChartThroughResetMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (logical : TexActualVirtualRecordMaterial k g)
    (Bparent Bc : Int) (s L m : Nat) (mp : 0<m)
    (layout : Bc=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m))
    (inlet stage localChild child returned : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (inletChart : ∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (inlet (Bparent+Int.ofNat s+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)))
    (stageRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (stage z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (inlet z))
    (branchExterior : ∀ z,z<Bc-1 → localChild z=stage z)
    (mount : child=localChild) (resetExterior : ∀ z,z<Bc → returned z=child z) :
    (∀ z,z<Bc-1 → stationarySlotOld (texEpochRecordGuidePos hg) (returned z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (inlet z)) ∧
    ∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (returned (Bparent+Int.ofNat s+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)) := by
  have rawHeld : ∀ z,z<Bc-1 → stationarySlotOld (texEpochRecordGuidePos hg) (returned z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (inlet z) := by
    intro z below
    have before : z<Bc :=by omega
    rw [resetExterior z before,mount,branchExterior z below]
    exact stageRaw z
  refine ⟨rawHeld,?_⟩
  intro i hi j
  let z:=Bparent+Int.ofNat s+Int.ofNat i
  have positiveTail : 0<(k+2)*m :=Nat.mul_pos (by omega) mp
  have bound : i+1<4*L+1+(k+2)*m :=by omega
  have lower : z+1<Bc := by
    unfold z
    rw [layout]
    have cast : Int.ofNat (i+1)=Int.ofNat i+1 :=(Int.ofNat_add_ofNat i 1).symm
    rw [Int.add_assoc (Bparent+Int.ofNat s) (Int.ofNat i) 1,←cast]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _
  have below : z<Bc-1 :=by omega
  have sharedOld:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E (inlet z) j
  have sharedNew:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E (returned z) j
  change texActualSelectedRecordColumnMaterial hp hd hr hg E (returned z) j=_
  rw [←sharedNew,rawHeld z below,sharedOld]
  exact inletChart i hi j

end TwoTapes.Physical.Preparation
