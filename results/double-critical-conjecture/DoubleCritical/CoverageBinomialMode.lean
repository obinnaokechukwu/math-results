module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Basic
import Lean.Elab.Tactic.Omega

/-! # Exact binomial mode and conditioning denominator, §6.5.
Use uniform draws from n outcomes and mark a of them. The integer mass
at count k is choose(n,k) a^k (n-a)^(n-k), so the result includes the
endpoint experiments and avoids all division or floating-point errors.
At k=a the mass is maximal by adjacent-count comparison. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators

def markMass (n a k : ℕ) : ℕ := n.choose k*a^k*(n-a)^(n-k)

theorem mark_mass_step (n a k : ℕ) (hk : k<n) :
    markMass n a (k+1)*((k+1)*(n-a)) = markMass n a k*((n-k)*a) := by
  unfold markMass
  rw [pow_succ a k,show (n-a)^(n-k)=(n-a)^(n-(k+1))*(n-a) by
    rw [←pow_succ]; congr 1; omega]
  calc
    _ = (n.choose (k+1)*(k+1))*(a^k*a)*(n-a)^(n-(k+1))*(n-a) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq]; ac_rfl

theorem mark_mass_increases (n a k : ℕ) (ha : a<n) (hk : k<a) :
    markMass n a k≤markMass n a (k+1) := by
  have hd : 0<(k+1)*(n-a) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mark_mass_step n a k (hk.trans ha)]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_comm (n-k) a]
    exact Nat.mul_le_mul (by omega) (by omega))

theorem mark_mass_decreases (n a k : ℕ) (hk : a≤k) (hn : k<n) :
    markMass n a (k+1)≤markMass n a k := by
  have hd : 0<(k+1)*(n-a) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mark_mass_step n a k hn]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_comm (n-k) a]
    exact Nat.mul_le_mul (by omega) (by omega))

/-- The degenerate endpoints are included; no use of an undefined
successive-probability ratio at a zero mass. -/
theorem mark_mass_mode (n a k : ℕ) (ha : a≤n) (hk : k≤n) :
    markMass n a k≤markMass n a a := by
  by_cases h0 : a=0
  · subst a
    by_cases hk0:k=0
    · subst k; exact le_rfl
    · simp [markMass,hk0]
  by_cases h1 : a=n
  · subst a
    by_cases hkn:k=n
    · subst k; exact le_rfl
    · have hpos : n-k≠0 := by omega
      simp [markMass,hpos]
  have han : a<n := lt_of_le_of_ne ha h1
  by_cases hka : k≤a
  · have hh : ∀ x y : ℕ,x≤y → y≤a → markMass n a x≤markMass n a y := by
      intro x y he
      induction he with
      | refl => intro _; exact le_rfl
      | @step y hy ih =>
        intro hya
        exact (ih (by omega)).trans (mark_mass_increases n a y han (by omega))
    exact hh k a hka le_rfl
  · have hh : ∀ x y : ℕ,a≤x → x≤y → y≤n → markMass n a y≤markMass n a x := by
      intro x y hax hxy
      induction hxy with
      | refl => intro _; exact le_rfl
      | @step y hy ih =>
        intro hyn
        exact (mark_mass_decreases n a y (hax.trans hy) (by omega)).trans (ih (by omega))
    exact hh a k le_rfl (by omega) hk

/-- At least a 1/(n+1) fraction of all independent uniform marking
experiments have the desired exact number of marked positions. -/
theorem mark_mode_denominator (n a : ℕ) (ha : a≤n) :
    n^n≤(n+1)*markMass n a a := by
  have hsum : n^n=∑ k∈Finset.range (n+1),markMass n a k := by
    have he := add_pow a (n-a) n
    rw [Nat.add_sub_of_le ha] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    unfold markMass
    ac_rfl
  calc
    _ = _ := hsum
    _ ≤ ∑ _k∈Finset.range (n+1),markMass n a a :=
      Finset.sum_le_sum (fun k hk=>mark_mass_mode n a k ha (by
        have hl := Finset.mem_range.mp hk; omega))
    _ = _ := by simp

end DoubleCritical.FiniteExposure
