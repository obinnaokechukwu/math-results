module
public import WindowTexActualDonorProtectedMaterial
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexRefinedActualFullBpPut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal donor-protected navigation decoder used by both
actual first-direct branches reads the same allocated-slot low field
as the true selected raw allocator reader. This is not the independent
short-ruler low or classifier high. -/
theorem texActualSelectedDonorSlotLowEqMaterial {p a : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) :
    rulerLowBit (unitRulerBits (unitRulerOld hN
      (unitRulerOld hw (unitRulerOld ha (texActualDonorProtectedMaterial hp hA w).2.2.2.2))))=
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
        (stationarySlotOld (by decide : 0<2) w))) := by
  rfl

/-- The same real two-ended Bp chart supplies the child's right-corner
seek on the subcorridor starting at D=Bp+s. Positive parent s means
that D is strictly beyond the original Bp bit. -/
theorem texActualSelectedFirstIngressRightGuideChartMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (tape : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Bp Bc D : Int) (s : Nat) (sp : 0<s) (atD : D=Bp+Int.ofNat s)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (tape z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0) :
    ∀ z,D≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (tape z)=(1:Fin 2))=
        decide (z=Bc-1) := by
  intro z lo hi
  have pos : (0:Int)<(s:Int) := Int.ofNat_lt.mpr sp
  have d : D=Bp+(s:Int) := atD
  have away : z≠Bp := by omega
  rw [guide z (by omega) hi]
  by_cases hit : z=Bc-1
  · simp [hit]
  · simp [away,hit]

end TwoTapes.Physical.Preparation
