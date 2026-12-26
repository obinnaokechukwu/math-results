module
public import WindowTexActualCleanFirstParentRecordChartThroughResetMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual original parent's tagged physical RecordEnd is not a
virtual head mark or a consequence of I1's data chart. Once the real
entering writer has supplied this separate end-bit chart, the native
startup observer and the actual strict-child/reset raw-B custody
carry it to the same parent stationary span at range six. No new
record terminator is assumed to have been written in this phase. -/
theorem texActualCleanParentRecordEndAfterResetMaterial {p b h k : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (Bparent Bc : Int) (s L m : Nat) (mp : 0<m)
    (layout : Bc=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m))
    (initial inlet returned : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let readEnd:=fun w:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)=>
      stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))
    (∀ i≤4*L,readEnd (initial (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ z,readEnd (inlet z)=readEnd (initial z)) →
    (∀ z,z<Bc-1 → stationarySlotOld gr (returned z)=stationarySlotOld gr (inlet z)) →
    ∀ i≤4*L,readEnd (returned (Bparent+Int.ofNat s+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0) := by
  intro gr readEnd original startup rawHeld i hi
  let z:=Bparent+Int.ofNat s+Int.ofNat i
  have positiveTail : 0<(k+2)*m :=Nat.mul_pos (by omega) mp
  have bound : i+1<4*L+1+(k+2)*m :=by omega
  have lower : z+1<Bc := by
    unfold z
    rw [layout]
    have cast : Int.ofNat (i+1)=Int.ofNat i+1 :=(Int.ofNat_add_ofNat _ _).symm
    rw [Int.add_assoc (Bparent+Int.ofNat s) (Int.ofNat i) 1,←cast]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _
  have below : z<Bc-1 :=by omega
  have kept : readEnd (returned z)=readEnd (inlet z) := by
    unfold readEnd
    rw [rawHeld z below]
  exact kept.trans ((startup z).trans (original i hi))

end TwoTapes.Physical.Preparation
