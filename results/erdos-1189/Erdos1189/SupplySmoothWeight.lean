module
public import Erdos1189.PrimeEulerProduct
public import Erdos1189.AvailableCount
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem finiteGeom_le_euler (a:ℝ) (ha0:0≤a) (ha1:a<1) (m:ℕ) :
    (∑ j:Fin m,a^j.val)≤(1-a)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range]
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg ha0 m]

/-- Actual smooth integers inject into finite exponent words, whose
reciprocal product mass is bounded by the true prime Euler product.
No unproved Euler-product identity for a truncation is assumed. -/
theorem smooth_roster_mass_le_euler (X:ℕ) (y:ℝ) (T:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X∧n.primeFactors⊆Nat.primesLE ⌊y⌋₊) :
    reciprocalMass T≤primeEulerProduct y := by
  classical
  let P:=Nat.primesLE ⌊y⌋₊
  let f:T→(P→Fin (X+1)):=fun n p=>⟨n.val.factorization p.val,by
    have h2:=Nat.two_le_of_mem_primesLE p.property
    have hmul: p.val*n.val.factorization p.val≤n.val:=Nat.mul_factorization_le
    have hle:n.val.factorization p.val≤p.val*n.val.factorization p.val:=by
      simpa using Nat.mul_le_mul_right (n.val.factorization p.val) (show 1≤p.val by omega)
    have hX: n.val≤X:=(hT _ n.property).2.1
    omega⟩
  have hf:Function.Injective f:=by
    intro n m he
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hT _ n.property).1.ne' (hT _ m.property).1.ne'
    intro p
    by_cases hp:p∈P
    · exact congrArg Fin.val (congrFun he ⟨p,hp⟩)
    · have hn:p∉n.val.primeFactors:=fun h=>hp ((hT _ n.property).2.2 h)
      have hm:p∉m.val.primeFactors:=fun h=>hp ((hT _ m.property).2.2 h)
      exact (Finsupp.notMem_support_iff.mp hn).trans (Finsupp.notMem_support_iff.mp hm).symm
  let G:(P→Fin (X+1))→ℝ:=fun w=>∏ p:P,((p.val:ℝ)⁻¹)^(w p).val
  have hG (n:T) : G (f n)=1/(n.val:ℝ):=by
    have hn:0<n.val:=(hT _ n.property).1
    have hprod : (∏ p∈P,p^n.val.factorization p)=n.val:=by
      calc
        _ = ∏ p∈n.val.primeFactors,p^n.val.factorization p := by
          symm
          apply prod_subset (hT _ n.property).2.2
          intro p hp hnot
          have he:n.val.factorization p=0:=Finsupp.notMem_support_iff.mp hnot
          simp [he]
        _ = _ := Nat.prod_factorization_pow_eq_self hn.ne'
    unfold G f
    simp only [inv_pow]
    rw [Finset.prod_inv_distrib,Finset.univ_eq_attach P]
    rw [Finset.prod_attach P (fun q:ℕ=>(q:ℝ)^n.val.factorization q)]
    simp only [←Nat.cast_pow,←Nat.cast_prod,hprod,one_div]
  have hW : reciprocalMass T=∑ n:T,G (f n):=by
    unfold reciprocalMass
    rw [←sum_attach T (fun n=>1/(n:ℝ)),←univ_eq_attach T]
    exact sum_congr rfl (fun n _=>(hG n).symm)
  rw [hW,←sum_image (fun a _ b _ h=>hf h)]
  calc
    _ ≤ ∑ w:(P→Fin (X+1)),G w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>prod_nonneg (fun _ _=>by positivity))
    _ = ∏ p:P,∑ j:Fin (X+1),((p.val:ℝ)⁻¹)^j.val := by
      unfold G
      exact (Fintype.prod_sum (fun p:P=>fun j:Fin (X+1)=>((p.val:ℝ)⁻¹)^j.val)).symm
    _ ≤ ∏ p:P,(1-1/(p.val:ℝ))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact sum_nonneg (fun _ _=>by positivity)
      · intro p _
        have h2:(2:ℝ)≤p.val:=by exact_mod_cast Nat.two_le_of_mem_primesLE p.property
        have hp0:0<(p.val:ℝ):=by linarith
        have hlt:(p.val:ℝ)⁻¹<1:=by rw [←one_div];exact (div_lt_iff₀ hp0).mpr (by linarith)
        simpa only [one_div] using finiteGeom_le_euler (p.val:ℝ)⁻¹ (by positivity) hlt (X+1)
    _ = _ := by
      rw [univ_eq_attach P,prod_attach P (fun p:ℕ=>(1-1/(p:ℝ))⁻¹)]
      rfl

end Erdos1189
