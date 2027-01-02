module
public import Erdos1189.ActualPrimeBinRoster
public import Erdos1189.ConstructionRoster
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Every actual retained type has at most h bins: each
of its actual upper endpoints is at least z^δ, while
the product of those endpoints is bounded by x≤z. -/
theorem construction_type_length_bound {I:Type*} [DecidableEq I]
    {b h x:ℕ} {large:Fin b↪I} {u:I→ℕ}
    (z δ:ℝ) (hz:1<z) (hδ:0<δ) (hceil:1≤δ*(h:ℝ))
    (hx:(x:ℝ)≤z) (hu:∀ a,z^δ≤(u a:ℝ))
    (A:ConstructionType large u x) : A.val.card≤h := by
  by_contra hn
  have hk:(h:ℝ)<(A.val.card:ℝ):=by exact_mod_cast lt_of_not_ge hn
  have hExp:1<δ*(A.val.card:ℝ):=hceil.trans_lt (mul_lt_mul_of_pos_left hk hδ)
  have hprod : z^(δ*(A.val.card:ℝ))≤∏ a∈A.val,(u a:ℝ) := by
    rw [Real.rpow_mul_natCast (by linarith:0≤z),←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun a _=>hu a)
  have hxprod:(∏ a∈A.val,(u a:ℝ))≤(x:ℝ):=by exact_mod_cast A.property.2
  have hgt:z<z^(δ*(A.val.card:ℝ)):=calc
    z=z^(1:ℝ):=(Real.rpow_one _).symm
    _ < _ :=Real.rpow_lt_rpow_of_exponent_lt hz hExp
  exact (not_lt_of_ge (hprod.trans (hxprod.trans hx))) hgt

/-- Concrete retained bin endpoint supplies the preceding
lower bound from a genuine retained prime. -/
theorem retained_type_length (P:PrimeBinParameters)
    (z δ:ℝ) (x:ℕ) (hz:1<z) (hδ:0<δ)
    (hlo:P.lo=z^δ) (hh:P.h=⌈1/δ⌉₊) (hx:(x:ℝ)≤z)
    (large:Fin b↪RetainedPrimeBin P)
    (A:ConstructionType large (fun a=>rawPrimeBinEnd P a.val) x) :
    A.val.card≤P.h := by
  have hceil:1≤δ*(P.h:ℝ):=by
    rw [hh]
    have hc:=mul_le_mul_of_nonneg_left (Nat.le_ceil (1/δ)) hδ.le
    rw [mul_div_cancel₀ 1 hδ.ne'] at hc
    exact hc
  apply construction_type_length_bound z δ hz hδ hceil hx _ A
  intro a
  let q:RetainedPrimeCode P a:=fun _=>⟨0,retainedPrimeLevel_pos P a⟩
  have hp:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
    roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  have h1:=(rawPrimeBin_prime_range P a.val hp).2.2.1
  have h2:=(rawPrimeBin_end P a.val hp).1
  rw [hlo] at h1
  exact h1.le.trans (by exact_mod_cast h2)

end Erdos1189
