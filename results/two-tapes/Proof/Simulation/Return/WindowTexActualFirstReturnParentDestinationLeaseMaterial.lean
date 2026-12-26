module
public import WindowTexActualFirstReturnParentDestinationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual parent destination geometry used by both the measured
return positioning and the following selected tuple write. The
lease is derived by elementary typed integer inequalities, not by
the endpoint alone. -/
theorem texActualFirstReturnParentDestinationLeaseMaterial
    (A1 Bp Bc : Int) (s center d : Nat) (radius : d≤center)
    (rightRoom : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤Bc-2)
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ z,A1≤z→z≤A1+Int.ofNat (2*d) → ownsA z)
    (leaseB : ∀ z,Bp≤z→z≤Bc → ownsB z)
    (grant : ∀ i<2*d+1,writesB (Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d+Int.ofNat i)) :
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    (∀ i≤2*d,ownsA (A1+Int.ofNat i)) ∧
    (∀ i≤center,ownsB (Bp+Int.ofNat s+Int.ofNat i)) ∧
    (∀ i<2*d+1,ownsB (Dleft+Int.ofNat i) ∧ writesB (Dleft+Int.ofNat i)) ∧
    Bp≤Dleft ∧ Dhigh≤Bc-2 := by
  intro Dleft Dhigh
  have leftBound : Bp≤Dleft := by
    change Bp≤Bp+(s:Int)+(center:Int)-(d:Int)
    omega
  have highBound : Dhigh≤Bc-2 := by
    change Bp+(s:Int)+(center:Int)-(d:Int)+(2*d:Int)≤Bc-2
    simp only [Int.ofNat_eq_natCast] at rightRoom
    omega
  refine ⟨?_,?_,?_,leftBound,highBound⟩
  · intro i hi
    apply leaseA
    · simp only [Int.ofNat_eq_natCast]; omega
    · exact Int.add_le_add_left (Int.ofNat_le.mpr hi) _
  · intro i hi
    apply leaseB
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast] at rightRoom ⊢; omega
  · intro i hi
    refine ⟨leaseB _ ?_ ?_,grant i hi⟩
    · have nonneg : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
      have grow:=Int.add_le_add_left nonneg Dleft
      rw [Int.add_zero] at grow
      exact leftBound.trans grow
    · have bound : Int.ofNat i≤Int.ofNat (2*d) := Int.ofNat_le.mpr (by omega)
      have leHigh : Dleft+Int.ofNat i≤Dhigh := Int.add_le_add_left bound _
      exact leHigh.trans (highBound.trans (by omega))

theorem texActualFirstReturnStagedOddEndMaterial
    (f : Nat→Fin 2) (d : Nat)
    (chart : ∀ i<2*d+1,f i=(if i+1=2*d+1 then 1 else 0)) :
    ∀ i≤2*d,f i=(if i=2*d then 1 else 0) := by
  intro i hi
  have raw:=chart i (by omega)
  by_cases final : i=2*d
  · have h : i+1=2*d+1 := by omega
    rw [ite_eq_left h] at raw
    rw [ite_eq_left final]
    exact raw
  · have h : i+1≠2*d+1 := by omega
    rw [ite_eq_right h] at raw
    rw [ite_eq_right final]
    exact raw

end TwoTapes.Physical.Preparation
