module
public import WindowTexActualSelectedSlotOneRepositionMaterial
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected next slot starts at A2, using the
native installed whole-slot high reader on its true chosen
parent physical carrier, not the temporary short cap. -/
theorem texActualSelectedEnlargedAdvanceA2FromA1Material {p a b : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (A1 : Int) (K m L : Nat) (kp : 0<K) (mp : 0<m) (two : 2*m≤L)
    (atA : c.headA=A1)
    (chart : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i<K*L,ownsA (A1+Int.ofNat i)) :
    let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let T:=texActualAdvanceFirstSlotTableMaterial (b:=b) high
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=K*m+1
    ReadOnlyBankRun T seed paid 3 (A1+Int.ofNat (K*m)) c.headB ownsA ownsB ∧
    paid≤(K+1)*L := by
  intro high T seed paid
  have room : K*m<K*L := Nat.mul_lt_mul_of_pos_left (by omega : m<L) kp
  have aLease (i : Nat) (hi : i≤K*m) : ownsA (c.headA+Int.ofNat i) := by
    rw [atA]
    exact lease i (hi.trans_lt room)
  have seen (i : Nat) (hi : i<K*m) : high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=K*m) := by
    rw [atA]
    exact chart i hi
  have measured:=texActualAdvanceFirstSlotMeasuredMaterial high c (K*m) (Nat.mul_pos kp mp)
    entry seen ownsA ownsB aLease park
  have hEnd : c.headA+Int.ofNat (K*m)=A1+Int.ofNat (K*m) := by rw [atA]
  rw [hEnd] at measured
  refine ⟨measured,?_⟩
  have bound : K*m≤K*L := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul,Nat.one_mul]
  dsimp [paid]
  omega

end TwoTapes.Physical.Preparation
