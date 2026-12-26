module
public import WindowTexActualFirstReturnedLaneCoordinatesMaterial
public import WindowTexActualVirtualExitRelationMaterial
public import WindowTexActualFirstReturnParentChartsMaterial
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The true physical comparator's two mark charts after the
selected child plus actual 79-state return. Outside its written
subinterval the old raw tuple survives even though new entering
guide bits were authored. Inside it the actual returned child
column is the source. The returned mark coordinate is derived
from that same child's virtual run, not independently elected. -/
theorem texActualFirstReturnedLanePhysicalChartsMaterial
    {Q A p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<h) (G : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (cursor L m e : Nat) (fit : m≤L) (Dp Bc : Int)
    (read : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Fin k→Bool)
    (child before : Configuration Q A (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry logicalOut : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child before entry logicalOut rows)
    (outB : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    (∀ w,marked w lane=returned w) →
    (∀ i≤4*L,returned (before.tapeB (Dp+Int.ofNat i))=decide (i=2*L)) →
    (∀ i<4*m+1,data (outB (Dleft+Int.ofNat i))=data (before.tapeB (Bc+Int.ofNat e+Int.ofNat i))) →
    (∀ z,(∀ i<4*m+1,z≠Dleft+Int.ofNat i) → stationarySlotOld gr (outB z)=stationarySlotOld gr (before.tapeB z)) →
    (∀ i<4*L+1,enter (outB (Dp+Int.ofNat i))=decide (i=2*L)) →
    let p0:=2*L
    let q0:=(Int.ofNat p0+logicalOut.head lane-entry.head lane).toNat
    let used:=if q0<p0 then p0-q0 else q0-p0
    q0≤4*L ∧ used≤m ∧
    (∀ i≤max p0 q0,enter (outB (Dp+Int.ofNat i))=decide (i=p0) ∧
      returned (outB (Dp+Int.ofNat i))=decide (i=q0)) := by
  intro gr data returned enter Dleft markedFactor parentMarks written rawExterior cues p0 q0 used
  obtain ⟨reports,virtual,_events,_entryChart,exitChart⟩:=exit
  obtain ⟨qCast,qCap,qLeft,qRight,usedCap,inWindow,offWindow⟩:=
    texActualFirstReturnedLaneCoordinatesMaterial source cursor L m fit entry logicalOut reports virtual lane
  have qCap' : q0≤4*L := qCap
  have usedCap' : used≤m := usedCap
  have mFit : 2*m≤2*L := by omega
  have leftSum : (2*L-2*m)+2*m=2*L := Nat.sub_add_cancel mFit
  refine ⟨qCap',usedCap',?_⟩
  intro i hi
  have cap : i≤4*L := hi.trans (Nat.max_le.mpr ⟨by dsimp [p0]; omega,qCap'⟩)
  refine ⟨cues i (Nat.lt_succ_of_le cap),?_⟩
  by_cases inside : 2*L-2*m≤i ∧ i≤2*L+2*m
  · let j:=i-(2*L-2*m)
    have ji : j+(2*L-2*m)=i := Nat.sub_add_cancel inside.1
    obtain ⟨jCap,markIff⟩:=inWindow i cap inside.1 inside.2
    have jCap' : j≤4*m := jCap
    have addr : Dleft+Int.ofNat j=Dp+Int.ofNat i := by
      change Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat j=_
      have c1:=congrArg Int.ofNat ji
      have c2:=congrArg Int.ofNat leftSum
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at c1 c2 ⊢
      omega
    have tuple:=written j (Nat.lt_succ_of_le jCap')
    rw [addr] at tuple
    have value0:=congrArg (fun d : Fin p=>(E d lane).2) tuple
    have value : returned (outB (Dp+Int.ofNat i))=returned (before.tapeB (Bc+Int.ofNat e+Int.ofNat j)) := value0
    have childMark := (exitChart ⟨j,Nat.lt_succ_of_le jCap'⟩ lane).2
    change marked (before.tapeB (Bc+Int.ofNat e+Int.ofNat j)) lane=
      decide (entry.head lane+Int.ofNat j-Int.ofNat (2*m)=logicalOut.head lane) at childMark
    rw [markedFactor] at childMark
    exact value.trans (childMark.trans (decide_eq_decide.mpr markIff))
  · have notMarks:=offWindow i cap inside
    have no : ∀ j<4*m+1,Dp+Int.ofNat i≠Dleft+Int.ofNat j := by
      intro j hj eq
      apply inside
      change Dp+Int.ofNat i=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)+Int.ofNat j at eq
      have c2:=congrArg Int.ofNat leftSum
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at eq c2
      constructor <;> omega
    have raw:=rawExterior _ no
    have equal : returned (outB (Dp+Int.ofNat i))=returned (before.tapeB (Dp+Int.ofNat i)) := by
      unfold returned data texActualFirstReturnBDataMaterial texActualFirstReturnBRecordBodyMaterial
      rw [raw]
    have old := parentMarks i cap
    have notP : i≠2*L := notMarks.1
    have notQ : i≠q0 := notMarks.2
    exact equal.trans (old.trans ((decide_eq_false notP).trans (decide_eq_false notQ).symm))

end TwoTapes.Physical.Preparation
