module
public import WindowTexActualSelectedAllocatorNavA
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- In the genuine allocated tiling of the selected A corridor,
the first selected slot-low encountered in the reverse home
scan lies at reverse offset width-1. The exact native tiled
NavA endpoint chart is used, not the shorter unit-ruler chart
or uniqueness of the home marker. In the actual startup width
is K*m and slots=2^u; native width-times-slots gives K*L. -/
theorem texActualSelectedAllocatedFirstReverseLowMaterial {q a b r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (c : Configuration q (2*TexSelectedAllocatorFullA r a) b)
    (A1 : Int) (slots width : Nat) (slotsPos:0<slots) (widthPos:0<width)
    (atA : c.headA=A1+Int.ofNat (slots*width-1)) :
    let low:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld (by decide : 0<2) w)))
    (∀ j<slots,∀ t<width,low (c.tapeA (A1+Int.ofNat (j*width+t)))=decide (t=0)) →
    width-1<slots*width ∧
    (∀ i<width-1,low (c.tapeA (c.headA-Int.ofNat i))=false) ∧
    low (c.tapeA (c.headA-Int.ofNat (width-1)))=true := by
  intro low chart
  have split : slots*width=(slots-1)*width+width := by
    calc
      slots*width=((slots-1)+1)*width := congrArg (fun n:Nat=>n*width) (by omega)
      _=(slots-1)*width+width := by rw [Nat.add_mul,Nat.one_mul]
  have lastSlot:slots-1<slots := by omega
  have addr (i : Nat) (hi:i≤width-1) :
      c.headA-Int.ofNat i=A1+Int.ofNat ((slots-1)*width+(width-1-i)) := by
    rw [atA]
    simp only [Int.ofNat_eq_natCast]
    omega
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    rw [addr i (by omega),chart (slots-1) lastSlot (width-1-i) (by omega)]
    exact decide_eq_false (by omega)
  · rw [addr (width-1) (Nat.le_refl _),Nat.sub_self,chart (slots-1) lastSlot 0 widthPos]
    rfl

end TwoTapes.Physical.Preparation
