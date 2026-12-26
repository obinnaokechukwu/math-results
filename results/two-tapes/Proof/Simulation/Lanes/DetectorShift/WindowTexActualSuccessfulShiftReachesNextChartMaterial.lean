module
public import WindowTexOriginalActualAllSuccessfulShiftMeasured
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Shifting the original signed W coordinate by the measured
incoming length changes its predicted center, not its logical
tape coordinate. This is valid in both real orientations. -/
theorem texActualSuccessfulShiftCoordinateMaterial {k : Nat}
    (center : Fin k→Int) (reverse : Fin k→Bool) (used : Fin k→Nat)
    (m i : Nat) (j : Fin k) :
    texActualSignedWindowColumnMaterial (texActualSignedShiftedCenterMaterial center reverse used)
      reverse m i j=texActualSignedWindowColumnMaterial center reverse m (used j+i) j := by
  unfold texActualSignedWindowColumnMaterial texActualSignedShiftedCenterMaterial
  cases sign : reverse j with
  | false =>
    change center j+(used j:Int)+(i:Int)-((3*m:Nat):Int)=
      center j+((used j+i:Nat):Int)-((3*m:Nat):Int)
    omega
  | true =>
    change center j-(used j:Int)+((3*m:Nat):Int)-(i:Int)=
      center j+((3*m:Nat):Int)-((used j+i:Nat):Int)
    omega

/-- The complete actually measured physical 73k shift produces
the genuine next-center W chart. The old retained W chart is
the returned child's actual virtual output; the saved incoming
glyphs are from the entering virtual record and are outside
that child's head envelope. The only physical result used is
the actually measured causal all-lane chart, not an assumed
next-center or simulated tape image. -/
theorem texActualSuccessfulShiftReachesNextChartMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W : Int) (m : Nat) (used : Fin k→Nat) (within : ∀ j,used j≤m)
    (base finish : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (entry out : TexActualVirtualRecordMaterial k g) (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source m cursor entry=some (out,rows))
    (center : Fin k→Int) (reverse : Fin k→Bool)
    (oldFit : ∀ j,center j-(m:Int)≤entry.head j ∧ entry.head j≤center j+(m:Int))
    (oldChart : TexActualSignedWindowChartMaterial W m center reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) base out)
    (saved : ∀ j t,t<used j→
      (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat t))) j).1=
        entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+t) j))
    (chart : TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base k finish) :
    TexActualSignedWindowChartMaterial W m (texActualSignedShiftedCenterMaterial center reverse used) reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) finish out ∧
    (∀ j i,i<used j→texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j=
      (out.data j (texActualSignedWindowColumnMaterial center reverse m i j),true)) ∧
    (∀ j i,i<m→(texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j).2=decide (i<used j)) := by
  have moves := (texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out rows actual).2
  refine ⟨?_,?_,?_⟩
  · intro i hi j
    let field := fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l
    have value := chart.shifted j j.isLt i hi
    have coordinate := texActualSuccessfulShiftCoordinateMaterial center reverse used m i j
    change (field (finish.tapeB (W+Int.ofNat i)) j).1=
        out.data j (texActualSignedWindowColumnMaterial (texActualSignedShiftedCenterMaterial center reverse used) reverse m i j) ∧
      (field (finish.tapeB (W+Int.ofNat i)) j).2=
        decide (texActualSignedWindowColumnMaterial (texActualSignedShiftedCenterMaterial center reverse used) reverse m i j=out.head j)
    rw [coordinate]
    by_cases keep : i≤6*m-used j
    · have cap:used j+i≤6*m:=by have h:=within j; omega
      rw [ite_eq_left keep] at value
      have old:=oldChart (used j+i) cap j
      exact ⟨(congrArg Prod.fst value).trans old.1,(congrArg Prod.snd value).trans old.2⟩
    · let t:=i-(6*m-used j+1)
      have small:t<used j:=by have h:=within j; dsimp [t]; omega
      have index:used j+i=6*m+1+t:=by have h:=within j; dsimp [t]; omega
      rw [ite_eq_right keep] at value
      have glyph := saved j t small
      have locality := texActualVirtualRunOldWindowSavedSuffixData source m cursor t entry out rows actual center reverse j (oldFit j)
      have exclusion : texActualSignedWindowColumnMaterial center reverse m (6*m+1+t) j≠out.head j := by
        have e:=moves j
        change entry.head j-(m:Int)≤out.head j ∧ out.head j≤entry.head j+(m:Int) at e
        have f:=oldFit j
        unfold texActualSignedWindowColumnMaterial
        cases sign : reverse j with
        | false =>
          change center j+((6*m+1+t:Nat):Int)-((3*m:Nat):Int)≠out.head j
          omega
        | true =>
          change center j+((3*m:Nat):Int)-((6*m+1+t:Nat):Int)≠out.head j
          omega
      rw [index]
      exact ⟨(congrArg Prod.fst value).trans (glyph.trans locality.symm),
        (congrArg Prod.snd value).trans (decide_eq_false exclusion).symm⟩
  · intro j i hi
    have cap:i≤6*m:=by have h:=within j; omega
    exact (chart.emitted j j.isLt i hi).trans
      (congrArg (fun z=> (z,true)) (oldChart i cap j).1)
  · intro j i hi
    exact chart.valid j j.isLt i hi

end TwoTapes.Physical.Preparation
