module

public import DoubleCritical.ExponentialDominance
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! # Exact source parameters and a polynomial envelope for arbitrary marks.
The least power of two is selected by Nat.find, not postulated. Its
minimality yields D<12 f q. All polynomial quantities are dominated
by one fixed C d^7 term, which the elementary large-d lemma makes
smaller than 2^(d/8). -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth

def fGeneral (d : ℕ) : ℕ := 6*d+3
def qGeneral (d : ℕ) : ℕ := 5*d
def pGeneral (d : ℕ) : ℕ := 3^(d-1)
def sGeneral (d : ℕ) : ℕ := 9*pGeneral d
def MGeneral (d : ℕ) : ℕ := 4096*d

theorem power_above (n : ℕ) : ∃ k : ℕ,n≤2^k := ⟨n,nat_le_two_pow n⟩
noncomputable def leastPowerExponent (n : ℕ) : ℕ := Nat.find (power_above n)
noncomputable def leastPower (n : ℕ) : ℕ := 2^leastPowerExponent n

theorem least_power_above (n : ℕ) : n≤leastPower n := Nat.find_spec (power_above n)

theorem least_power_lt_double (n : ℕ) (hn : 1<n) : leastPower n<2*n := by
  have hpos : 0<leastPowerExponent n := by
    by_contra hno
    have hz : leastPowerExponent n=0 := by omega
    have he := least_power_above n
    simp [leastPower,hz] at he
    omega
  have hsm : leastPowerExponent n-1<leastPowerExponent n := by omega
  have ht : (2:ℕ)^(leastPowerExponent n-1)<n :=
    Nat.lt_of_not_ge (Nat.find_min (power_above n) hsm)
  unfold leastPower
  rw [show leastPowerExponent n=(leastPowerExponent n-1)+1 by omega,pow_succ]
  simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right ht (by decide : 0<2)

noncomputable def DGeneral (d : ℕ) : ℕ := leastPower (6*fGeneral d*qGeneral d)
noncomputable def mGeneral (d : ℕ) : ℕ := 2*(DGeneral d)^2*MGeneral d
noncomputable def PGeneral (d : ℕ) : ℕ := fGeneral d*mGeneral d

def polyM : ℕ := 8192*540^2
def polyP : ℕ := 9*polyM
def polyEnvelope : ℕ := 4096*polyP

theorem general_D_bound (d : ℕ) (hd : 1≤d) : DGeneral d≤540*d^2 := by
  have hf : fGeneral d≤9*d := by unfold fGeneral; omega
  have hn : 1<6*fGeneral d*qGeneral d := by
    have hf' : 0<fGeneral d := by unfold fGeneral; omega
    have hq' : 1≤qGeneral d := by unfold qGeneral; omega
    have hprod : 1≤fGeneral d*qGeneral d := Nat.mul_pos hf' (by omega)
    rw [Nat.mul_assoc]; omega
  have he := (least_power_lt_double (6*fGeneral d*qGeneral d) hn).le
  unfold DGeneral
  calc
    _ ≤ 2*(6*fGeneral d*qGeneral d) := he
    _ ≤ 2*(6*(9*d)*(5*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (by rfl))
    _ = _ := by ring

theorem general_m_bound (d : ℕ) (hd : 1≤d) : mGeneral d≤polyM*d^5 := by
  unfold mGeneral MGeneral polyM
  calc
    _ ≤ 2*(540*d^2)^2*(4096*d) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (general_D_bound d hd) 2))
    _ = _ := by ring

theorem general_P_bound (d : ℕ) (hd : 1≤d) : PGeneral d≤polyP*d^6 := by
  unfold PGeneral polyP
  have hf : fGeneral d≤9*d := by unfold fGeneral; omega
  calc
    _ ≤ (9*d)*(polyM*d^5) := Nat.mul_le_mul hf (general_m_bound d hd)
    _ = _ := by ring

theorem general_MP_bound (d : ℕ) (hd : 1≤d) : MGeneral d*PGeneral d≤polyEnvelope*d^7 := by
  unfold MGeneral polyEnvelope
  calc
    _ ≤ (4096*d)*(polyP*d^6) := Nat.mul_le_mul_left _ (general_P_bound d hd)
    _ = _ := by ring

/-- Sufficient common polynomial envelope, usable by all five error
estimates. General manuscript parameters are preserved exactly. -/
theorem choose_general_margin (n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ 8≤d ∧ 8∣d ∧
      mGeneral d≤2^(d/8) ∧ PGeneral d≤2^(d/8) ∧
      MGeneral d*PGeneral d≤2^(d/8) ∧ 1+qGeneral d≤2^(d/8) := by
  obtain ⟨d,hd,h8,hdvd,hdom⟩ := choose_large_d polyEnvelope 7 n₀
  have hd1 : 1≤d := by omega
  have hm : polyM*d^5≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  have hP : polyP*d^6≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  have hq : 1+qGeneral d≤polyEnvelope*d^7 := by
    have hq0 : 1+qGeneral d≤6*d := by unfold qGeneral; omega
    have hq1 : 6*d≤polyEnvelope*d^7 := by
      have hdp : d≤d^7 := by simpa using Nat.pow_le_pow_right hd1 (show 1≤7 by decide)
      exact Nat.mul_le_mul (by decide) hdp
    exact hq0.trans hq1
  exact ⟨d,hd,h8,hdvd,((general_m_bound d hd1).trans hm).trans hdom,
    ((general_P_bound d hd1).trans hP).trans hdom,(general_MP_bound d hd1).trans hdom,hq.trans hdom⟩

end DoubleCritical.ExplicitGrowth
