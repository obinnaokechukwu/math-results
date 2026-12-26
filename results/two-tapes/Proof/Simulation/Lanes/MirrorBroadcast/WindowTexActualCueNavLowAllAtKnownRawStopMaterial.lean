module
public import WindowTexActualCueNavLowEdgeOfRawStopEvidenceMaterial
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Preserve the globally observed navigation-low bit, including
cells outside the allocated positive frame. The reset writes only
its first tile; there the independently authored reset low chart
agrees with the same actual old allocator stop's tile-zero chart. -/
theorem texActualCueNavLowAllAtKnownRawStopMaterial {n a p B:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (T:Table n (2*TexSelectedAllocatorFullA p a) B)
    (seed:Configuration n (2*TexSelectedAllocatorFullA p a) B) (stop:Fin n)
    (A1:Int) (width observed:Nat)
    (reached reset cue:Int→Fin (2*TexSelectedAllocatorFullA p a))
    (early:∀t<observed,(run T seed t).state≠stop) (hit:(run T seed observed).state=stop)
    (raw:TexActualCueRawStopAndResetEvidenceMaterial hN hw ha hA hp T seed stop A1 width reached reset)
    (referenceLow:∀i<width,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      ((run T seed observed).tapeA (A1+Int.ofNat i))))=decide (i=0))
    (resetExterior:∀z,z<A1∨A1+Int.ofNat width≤z → reset z=reached z)
    (cueNav:∀z,texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z)):
    ∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp ((run T seed observed).tapeA z))) :=by
  obtain ⟨⟨time,firstOld,hitOld,held⟩,resetLow⟩:=raw
  have same:time=observed:=by
    by_contra h
    rcases lt_or_gt_of_ne h with earlier|later
    · exact early time earlier hitOld
    · exact firstOld observed later hit
  rw [same] at held
  intro z
  rw [cueNav]
  by_cases off:z<A1∨A1+Int.ofNat width≤z
  · rw [resetExterior z off]
    unfold texActualMovingStageNavReadMaterial
    rw [held]
  · have lower:A1≤z:=by omega
    have upper:z<A1+Int.ofNat width:=by omega
    let i:=(z-A1).toNat
    have cast:Int.ofNat i=z-A1:=Int.toNat_of_nonneg (by omega)
    have hi:i<width:=Int.ofNat_lt.mp (show Int.ofNat i<Int.ofNat width by rw [cast]; omega)
    have cell:z=A1+Int.ofNat i:=by rw [cast]; omega
    rw [cell]
    exact (resetLow i hi).1.trans (referenceLow i hi).symm

end TwoTapes.Physical.Preparation
