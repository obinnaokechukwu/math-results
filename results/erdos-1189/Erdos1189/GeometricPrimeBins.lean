module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Fixed ratio geometric intervals. Each upper endpoint is the
actual integer floor, truncated at the original range endpoint. -/
noncomputable def geometricBinCount (lo hi β:ℝ) : ℕ :=
  ⌈Real.log (hi/lo)/Real.log β⌉₊+1

noncomputable def geometricBinEnd (lo hi β:ℝ) (j:ℕ) : ℕ :=
  ⌊min hi (lo*β^(j+1))⌋₊

noncomputable def geometricBinPrimes (lo hi β:ℝ) (R:Finset ℕ) (j:ℕ) : Finset ℕ :=
  (Nat.primesLE (geometricBinEnd lo hi β j)).filter
    (fun p=>lo*β^j<(p:ℝ) ∧ p∉R)

theorem geometricBinCount_upper (lo hi β:ℝ) (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β) :
    (geometricBinCount lo hi β:ℝ)≤Real.log (hi/lo)/Real.log β+2 := by
  have hlog:0<Real.log β:=Real.log_pos hβ
  have hratio:1≤hi/lo:=(le_div_iff₀ hlo).mpr (by simpa using hhi)
  unfold geometricBinCount
  rw [Nat.cast_add,Nat.cast_one]
  have hh:=Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hratio) hlog.le)
  linarith

theorem geometricBinCount_covers (lo hi β:ℝ) (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β) :
    hi≤lo*β^(geometricBinCount lo hi β) := by
  have hhi0:0<hi:=hlo.trans_le hhi
  have hβ0:0<β:=by linarith
  have hlog:0<Real.log β:=Real.log_pos hβ
  have hC:Real.log (hi/lo)/Real.log β≤(geometricBinCount lo hi β:ℝ):=by
    unfold geometricBinCount
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (Real.log (hi/lo)/Real.log β)]
  have hh:Real.log (hi/lo)≤(geometricBinCount lo hi β:ℝ)*Real.log β:=(div_le_iff₀ hlog).mp hC
  rw [Real.log_div hhi0.ne' hlo.ne'] at hh
  apply (Real.log_le_log_iff hhi0 (mul_pos hlo (pow_pos hβ0 _))).mp
  rw [Real.log_mul hlo.ne' (pow_ne_zero _ hβ0.ne'),Real.log_pow]
  linarith

theorem geometricBinPrimes_spec (lo hi β:ℝ) (R:Finset ℕ) (j p:ℕ)
    (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β) :
    p∈geometricBinPrimes lo hi β R j↔p.Prime ∧ p∉R ∧ lo*β^j<(p:ℝ) ∧
      (p:ℝ)≤hi ∧ (p:ℝ)≤lo*β^(j+1) := by
  have hβ0:0<β:=by linarith
  have hMin:0≤min hi (lo*β^(j+1)):=le_min (hlo.le.trans hhi) (by positivity)
  unfold geometricBinPrimes geometricBinEnd
  rw [mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hMin,le_min_iff]
  tauto

/-- Actual unreserved primes in the original range are covered by
exactly one of the finite geometric bins. -/
theorem geometricBin_cover (lo hi β:ℝ) (R:Finset ℕ) (p:ℕ)
    (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β)
    (hp:p.Prime) (hR:p∉R) (hpLo:lo<(p:ℝ)) (hpHi:(p:ℝ)≤hi) :
    ∃ j<geometricBinCount lo hi β,p∈geometricBinPrimes lo hi β R j := by
  let N:=geometricBinCount lo hi β
  have hE:∃ n:ℕ,(p:ℝ)≤lo*β^n:=⟨N,hpHi.trans (geometricBinCount_covers lo hi β hlo hhi hβ)⟩
  let n:=Nat.find hE
  have hn:(p:ℝ)≤lo*β^n:=Nat.find_spec hE
  have hn0:0<n:=by
    by_contra! h
    have he:n=0:=by omega
    rw [he,pow_zero,mul_one] at hn
    linarith
  have hnN:n≤N:=Nat.find_min' hE (hpHi.trans (geometricBinCount_covers lo hi β hlo hhi hβ))
  let j:=n-1
  have hj:j+1=n:=by unfold j;omega
  have hjN:j<N:=by omega
  have hprev:lo*β^j<(p:ℝ):=lt_of_not_ge (Nat.find_min hE (show j<n by omega))
  refine ⟨j,hjN,(geometricBinPrimes_spec lo hi β R j p hlo hhi hβ).mpr ⟨hp,hR,hprev,hpHi,?_⟩⟩
  rw [hj];exact hn

theorem geometricBin_disjoint (lo hi β:ℝ) (R:Finset ℕ)
    (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β) {i j:ℕ} (hne:i≠j) :
    Disjoint (geometricBinPrimes lo hi β R i) (geometricBinPrimes lo hi β R j) := by
  apply disjoint_left.mpr
  intro p hpi hpj
  have hpi':=(geometricBinPrimes_spec lo hi β R i p hlo hhi hβ).mp hpi
  have hpj':=(geometricBinPrimes_spec lo hi β R j p hlo hhi hβ).mp hpj
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hh:lo*β^(i+1)≤lo*β^j:=mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hβ.le (by omega)) hlo.le
    exact (not_lt_of_ge (hpi'.2.2.2.2.trans hh)) hpj'.2.2.1
  · have hh:lo*β^(j+1)≤lo*β^i:=mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hβ.le (by omega)) hlo.le
    exact (not_lt_of_ge (hpj'.2.2.2.2.trans hh)) hpi'.2.2.1

/-- Every actual prime in the bin lies at or below the integer upper
endpoint, which is at most β times that prime. -/
theorem geometricBin_endpoint_ratio (lo hi β:ℝ) (R:Finset ℕ) (j p:ℕ)
    (hlo:0<lo) (hhi:lo≤hi) (hβ:1<β) (hp:p∈geometricBinPrimes lo hi β R j) :
    p≤geometricBinEnd lo hi β j ∧ (geometricBinEnd lo hi β j:ℝ)≤β*(p:ℝ) := by
  have hmem:=(geometricBinPrimes_spec lo hi β R j p hlo hhi hβ).mp hp
  have hhi0:=hlo.trans_le hhi
  have hβ0:0<β:=by linarith
  have he:=Nat.floor_le (show 0≤min hi (lo*β^(j+1)) by positivity)
  refine ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1,?_⟩
  unfold geometricBinEnd
  apply he.trans
  apply (min_le_right _ _).trans
  rw [pow_succ,show lo*(β^j*β)=β*(lo*β^j) by ring]
  exact mul_le_mul_of_nonneg_left hmem.2.2.1.le (by linarith)

end Erdos1189
