module
public import Erdos1189.SmallBinSampling
public import Erdos1189.FiniteProductMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Exact joint code-and-symbol mass of the physical sample in one bin.
The code is uniform on the selected surviving word roster, and
conditional on it all prime symbols are independent. -/
noncomputable def smallBinMass {W Q:Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {P:Q → ℕ} (t:Q → Option W) (R:∀ q:Q,Finset (Fin (P q)))
    (S:∀ q:Q,W → Finset (Fin (P q))) (z:W × (∀ q:Q,Fin (P q))) : ℝ :=
  (1/(Fintype.card W:ℝ))*finiteProductMass
    (fun q=>uniformDigitMass (reservedAlphabet (t q) (R q) (S q) z.1)) z.2

theorem smallBinMass_nonneg {W Q:Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {P:Q → ℕ} (t:Q → Option W) (R:∀ q:Q,Finset (Fin (P q)))
    (S:∀ q:Q,W → Finset (Fin (P q))) (z:W × (∀ q:Q,Fin (P q))) :
    0≤smallBinMass t R S z := by
  unfold smallBinMass
  exact mul_nonneg (by positivity)
    (finiteProductMass_nonneg _ (fun q x=>uniformDigitMass_nonneg _ _) _)

theorem smallBinMass_total {W Q:Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype Q] [DecidableEq Q] {P:Q → ℕ} (t:Q → Option W)
    (R:∀ q:Q,Finset (Fin (P q))) (S:∀ q:Q,W → Finset (Fin (P q)))
    (hS:∀ q w,(reservedAlphabet (t q) (R q) (S q) w).Nonempty) :
    ∑ z:W × (∀ q:Q,Fin (P q)),smallBinMass t R S z=1 := by
  rw [Fintype.sum_prod_type]
  unfold smallBinMass
  simp only [←Finset.mul_sum]
  have he (w:W):
      (∑ z:∀ q:Q,Fin (P q),finiteProductMass
        (fun q=>uniformDigitMass (reservedAlphabet (t q) (R q) (S q) w)) z)=1 :=
    finiteProductMass_total _ (fun q=>uniformDigitMass_total _ (Finset.card_pos.mpr (hS q w)))
  simp only [he,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h:(Fintype.card W:ℝ)≠0:=by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos:0<Fintype.card W))
  field_simp

/-- The marginal of the actual joint sample equals precisely the
uniform-code mixture used in the reservation lemma. -/
theorem smallBinMass_marginal {W Q:Type*} [Fintype W] [DecidableEq W]
    [Fintype Q] [DecidableEq Q] {P:Q → ℕ} (t:Q → Option W)
    (R:∀ q:Q,Finset (Fin (P q))) (S:∀ q:Q,W → Finset (Fin (P q)))
    (hS:∀ q w,(reservedAlphabet (t q) (R q) (S q) w).Nonempty)
    (q:Q) (x:Fin (P q)) :
    (∑ z:W × (∀ q:Q,Fin (P q)),if z.2 q=x then smallBinMass t R S z else 0)=
      reservationMarginal (t q) (R q) (S q) x := by
  rw [Fintype.sum_prod_type]
  have hrow (w:W):
      (∑ z:∀ q:Q,Fin (P q),if z q=x then smallBinMass t R S (w,z) else 0)=
        (1/(Fintype.card W:ℝ))*uniformDigitMass (reservedAlphabet (t q) (R q) (S q) w) x := by
    let μ:∀ q:Q,Fin (P q) → ℝ:=
      fun q=>uniformDigitMass (reservedAlphabet (t q) (R q) (S q) w)
    let v:∀ q:Q,Fin (P q):=fun r=>Classical.choose (hS r w)
    let v':∀ q:Q,Fin (P q):=Function.update v q x
    have hv:v' q=x:=Function.update_self q x v
    have hiff (z:∀ q:Q,Fin (P q)):
        z q=x ↔ ∀ j∈({q}:Finset Q),z j=v' j := by
      simp only [Finset.mem_singleton,forall_eq,hv]
    calc
      _ = (1/(Fintype.card W:ℝ))*finiteCylinderMass μ {q} v' := by
        unfold finiteCylinderMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        by_cases h:z q=x
        · rw [ite_eq_left h,ite_eq_left ((hiff z).mp h)]
          rfl
        · rw [ite_eq_right h,ite_eq_right (fun h'=>h ((hiff z).mpr h')),mul_zero]
      _ = _ := by
        rw [finiteCylinderMass_eq μ {q} v'
          (fun r=>uniformDigitMass_total _ (Finset.card_pos.mpr (hS r w))),
          Finset.prod_singleton,hv]
  simp only [hrow,reservationMarginal,←Finset.mul_sum]
  ring

/-- A sample of positive mass uses only genuinely surviving alphabets.
If a prescribed digit is reserved, its bin's sampled code must be
the unique restricting code. -/
theorem smallBinMass_symbol_support {W Q:Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {P:Q → ℕ} (t:Q → Option W) (R:∀ q:Q,Finset (Fin (P q)))
    (S:∀ q:Q,W → Finset (Fin (P q))) (z:W × (∀ q:Q,Fin (P q)))
    (hz:0<smallBinMass t R S z) (q:Q) :
    z.2 q∈reservedAlphabet (t q) (R q) (S q) z.1 ∧
      (z.2 q∈R q → t q=some z.1) := by
  have hmem:z.2 q∈reservedAlphabet (t q) (R q) (S q) z.1 := by
    by_contra h
    have hzero:uniformDigitMass (reservedAlphabet (t q) (R q) (S q) z.1) (z.2 q)=0:=by
      simp [uniformDigitMass,h]
    unfold smallBinMass finiteProductMass at hz
    rw [Finset.prod_eq_zero (Finset.mem_univ q) hzero,mul_zero] at hz
    exact (lt_irrefl _ hz)
  refine ⟨hmem,?_⟩
  intro hR
  by_contra h
  rw [reservedAlphabet,ite_eq_right h] at hmem
  exact (Finset.mem_sdiff.mp hmem).2 hR

end Erdos1189
