module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A head already inside a physically authored unique-origin corridor
can read back to that origin. The scan length is the actual signed
distance plus its final test, not an arbitrary chart size. -/
theorem texOriginalWritebackHomeChart (tape : Int → Fin b) (guide : Fin b → Bool)
    (home tip bound : Int) (left : home≤tip) (right : tip≤bound)
    (chart : ∀ z,home≤z → z≤bound → guide (tape z)=decide (z=home))
    (owns : Int → Prop) (lease : ∀ z,home≤z → z≤bound → owns z) :
    let n := (tip-home).toNat+1
    let addr := signedRulerAddress tip .left
    0<n ∧ addr (n-1)=home ∧
    (∀ i<n,guide (tape (addr i))=decide (i+1=n)) ∧
    ∀ i<n,owns (addr i) := by
  intro n addr
  have dist : Int.ofNat (tip-home).toNat=tip-home := Int.toNat_of_nonneg (by omega)
  have haddr (i : Nat) : addr i=tip-Int.ofNat i := by
    change tip+(-1)*Int.ofNat i=tip-Int.ofNat i
    omega
  have cap (i : Nat) (h : i<n) : Int.ofNat i≤tip-home := by
    have small : i≤(tip-home).toNat := by dsimp [n] at h; omega
    have cint : Int.ofNat i≤Int.ofNat (tip-home).toNat := Int.ofNat_le.mpr small
    rw [dist] at cint
    exact cint
  refine ⟨by dsimp [n]; omega,?_,?_,?_⟩
  · rw [haddr]
    change tip-Int.ofNat ((tip-home).toNat+1-1)=home
    rw [Nat.add_sub_cancel,dist]
    omega
  · intro i hi
    have iNonneg : 0≤Int.ofNat i := Int.natCast_nonneg _
    have ok := cap i hi
    rw [haddr,chart _ (by omega) (by omega)]
    have flag : (tip-Int.ofNat i=home)=(i+1=n) := propext (by
      constructor
      · intro h
        have integer : Int.ofNat i=Int.ofNat (tip-home).toNat := by rw [dist]; omega
        have index := Int.ofNat_inj.mp integer
        change i+1=(tip-home).toNat+1
        rw [index]
      · intro h
        change i+1=(tip-home).toNat+1 at h
        have index : i=(tip-home).toNat := by omega
        rw [index,dist]
        omega)
    simp only [flag]
  · intro i hi
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    have ok := cap i hi
    rw [haddr]
    exact lease _ (by omega) (by omega)

end TwoTapes.Physical.Preparation
