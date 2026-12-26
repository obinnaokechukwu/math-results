module
public import StagedDecoderReplay
public import WindowTexActualSignedFitExitMaterial
public import WindowTexActualMovingOrientedChildCaptureMaterial
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexOriginalWindowCopybackActualLaneFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Physical marked W columns produced by the literal paid return, and
the same actual strict virtual run, determine the real measured fit
indices. No prediction or separate exit witness. -/
theorem texActualMovingReturnedFitIndicesMaterial {q A p b h k g:Nat}
    (hp:0<p)(hd:0<2*(p*(UnitRulerB b)))(hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<h)
    (E:Fin p≃(Fin k→Fin g×Bool))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (m cursor:Nat)(W:Int)
    (center:Fin k→Int)(sign:Fin k→Bool)(used:Fin k→Nat)
    (cfg:Configuration q A (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (vin vout:TexActualVirtualRecordMaterial k g)(rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor vin=some (vout,rows))
    (oldFit:∀ l,center l-Int.ofNat m≤vin.head l∧vin.head l≤center l+Int.ofNat m)
    (words:∀ l i,i≤6*m→texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (cfg.tapeB (W+Int.ofNat i))) l=
      (vout.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=vout.head l))) :
    let reader:=fun (w:Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (l:Fin k)=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l
    TexActualSignedWindowChartMaterial W m center sign (fun w l=>(reader w l).1) (fun w l=>(reader w l).2) cfg vout ∧
    ∃ head:Fin k→Nat,(∀ l,head l≤6*m) ∧
      (∀ l i,i≤6*m→(reader (cfg.tapeB (W+Int.ofNat i)) l).2=decide (i=head l)) ∧
      (∀ l, (2*m+used l≤head l∧head l≤4*m+used l)↔
        (texActualSignedShiftedCenterMaterial center sign used l-Int.ofNat m≤vout.head l∧
         vout.head l≤texActualSignedShiftedCenterMaterial center sign used l+Int.ofNat m)) :=by
  intro reader
  have chart:TexActualSignedWindowChartMaterial W m center sign (fun w l=>(reader w l).1) (fun w l=>(reader w l).2) cfg vout:=by
    intro i hi l
    have same:=words l i hi
    exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
  have moves:=(texActualVirtualRunLengthAndHeadEnvelope source m cursor vin vout rows actual).2
  have tube (j:Fin k):center j-((2*m:Nat):Int)≤vout.head j∧vout.head j≤center j+((2*m:Nat):Int):=by
    have a:=oldFit j
    have b:=moves j
    change center j-(m:Int)≤vin.head j∧vin.head j≤center j+(m:Int) at a
    change vin.head j-(m:Int)≤vout.head j∧vout.head j≤vin.head j+(m:Int) at b
    omega
  classical
  have index (j:Fin k):=texActualSignedWindowHeadIndexMaterial center vout.head sign m j (tube j)
  let head:Fin k→Nat:=fun j=>Classical.choose (index j)
  have cap (j:Fin k):head j≤6*m:=(Classical.choose_spec (index j)).1
  have atHead (j:Fin k):texActualSignedWindowColumnMaterial center sign m (head j) j=vout.head j:=(Classical.choose_spec (index j)).2.1
  have unique (j:Fin k)(i:Nat):texActualSignedWindowColumnMaterial center sign m i j=vout.head j↔i=head j:=(Classical.choose_spec (index j)).2.2 i
  refine ⟨chart,head,cap,?_,?_⟩
  · intro j i hi
    exact (chart i hi j).2.trans (decide_eq_decide.mpr (unique j i))
  · intro j
    exact texActualSignedFitIntervalMaterial center vout.head sign used m (head j) j (atHead j)

end TwoTapes.Physical.Preparation
