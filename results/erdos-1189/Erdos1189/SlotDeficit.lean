module
public import Erdos1189.FiniteProductMass
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- The union bound on the original sample space, without conditioning
away the exceptional event. The event family may have missing rows. -/
theorem finitePatternUnion_bound {W R:Type*} [Fintype W] [Fintype R]
    (mass:W → ℝ) (hmass:∀ w,0≤mass w) (hit:R → W → Prop) [DecidableRel hit] :
    (∑ w:W,if (∃ r,hit r w) then mass w else 0) ≤
      ∑ r:R,∑ w:W,if hit r w then mass w else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  by_cases h:∃ r,hit r w
  · obtain ⟨r,hr⟩:=h
    rw [ite_eq_left ⟨r,hr⟩]
    have hs:(if hit r w then mass w else 0)≤
        ∑ r:R,if hit r w then mass w else 0 :=
      Finset.single_le_sum (f:=fun j:R=>if hit j w then mass w else 0)
        (fun j _=>by split <;> simp [hmass w]) (Finset.mem_univ r)
    simpa [hr] using hs
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun r _=>by split <;> simp [hmass w])

/-- The quantitative gap in the paper exceeds the exceptional
probability whenever a_i, n(A_s)≤x and x≥2. -/
theorem slot_gap {x a n:ℝ} (hx:2≤x) (ha:0<a) (hn:0<n)
    (hax:a≤x) (hnx:n≤x) :
    x⁻¹^4 < 1/(2*a*n) := by
  have hxp:0<x:=by linarith
  have hprod:a*n≤x*x:=mul_le_mul hax hnx hn.le hxp.le
  have hx2:2*x*x<x^4:=by
    nlinarith [mul_pos (show 0<x*x by positivity) (show 0<x^2-2 by nlinarith)]
  have hden:2*a*n<x^4:=by nlinarith
  rw [inv_pow,←one_div]
  exact one_div_lt_one_div_of_lt (by positivity) hden

/-- In (hit) the final alphabet cannot have a single spare symbol:
a strict integral deficit would exceed the one exceptional event. -/
theorem slot_count_forced {x:ℝ} {a W:ℕ} (hx:2≤x) (ha:0<a)
    (hW:W≤a) (hax:(a:ℝ)≤x)
    (hcover:1-x⁻¹^4≤(W:ℝ)/(a:ℝ)) : a=W := by
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hg:=slot_gap hx haR (by norm_num:0<(1:ℝ)) hax (by linarith: (1:ℝ)≤x)
  by_contra hne
  have hd:W+1≤a:=by omega
  have hdR:(W:ℝ)+1≤(a:ℝ):=by exact_mod_cast hd
  have hs:(W:ℝ)/(a:ℝ)≤1-1/(a:ℝ):=by
    apply (div_le_iff₀ haR).2
    have he:(1-1/(a:ℝ))*(a:ℝ)=(a:ℝ)-1:=by field_simp
    rw [he]
    linarith
  have hhalf:1/(2*(a:ℝ)*(1:ℝ))≤1/(a:ℝ):=
    one_div_le_one_div_of_le haR (by linarith)
  linarith

/-- A missing labelled row loses its whole allowance, and a prescription
not equal to the sole reservation loses at least half. Both are
incompatible with the same original near-unit covering event.
The weights are finite exact row allowances from (hit). -/
theorem slot_all_allowances_forced {R:Type*} [Fintype R]
    (x:ℝ) (hx:2≤x) (a:ℝ) (ha:0<a) (hax:a≤x)
    (n:R → ℝ) (hn:∀ r,0<n r) (hnx:∀ r,n r≤x)
    (mass:R → ℝ) (hm:∀ r,mass r≤1/(a*n r))
    (htotal:(∑ r:R,1/(a*n r))≤1)
    (hcover:1-x⁻¹^4≤∑ r:R,mass r) :
    ∀ r,mass r>1/(2*a*n r) := by
  classical
  intro r
  by_contra h
  have hbad:mass r≤1/(2*a*n r):=le_of_not_gt h
  have hg:=slot_gap hx ha (hn r) hax (hnx r)
  let F : R → ℝ:=fun j=>1/(a*n j)
  have hsum:∑ j:R,mass j≤∑ j:R,F j:=Finset.sum_le_sum (fun j _=>hm j)
  have hrest : (∑ j∈(Finset.univ:Finset R).erase r,mass j)≤
      ∑ j∈(Finset.univ:Finset R).erase r,F j :=
    Finset.sum_le_sum (fun j _=>hm j)
  have hs1:=Finset.sum_erase_add (Finset.univ:Finset R) mass (Finset.mem_univ r)
  have hs2:=Finset.sum_erase_add (Finset.univ:Finset R) F (Finset.mem_univ r)
  have hsplit:F r=2*(1/(2*a*n r)):=by
    unfold F
    ring
  change (∑ j:R,F j)≤1 at htotal
  linarith

end Erdos1189
