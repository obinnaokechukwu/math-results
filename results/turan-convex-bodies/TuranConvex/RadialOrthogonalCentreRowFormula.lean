module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace TuranConvex

/-- Exact finite directional row simplification for an orthogonal radial
centre component: boundary normalization Σq=1 and zero average under the
actual radial moment law cancel the mean and leave precisely D times the
finite spherical kernel minus the original value. -/
public theorem radial_orthogonal_centre_row_formula
    (r : ℕ) (lam : ℝ) (hlam : 0 < lam) (q c I : Fin (r+1) → ℝ)
    (hc : ∀ k,c k≠0) (m g : ℝ)
    (hSum : (∑ k,q k)=1)
    (hOrth : (∑ k,q k*(lam/(lam+(k.val:ℝ))))=0) :
    let D := 2*lam
    let M := fun k : Fin (r+1) => lam/(lam+(k.val:ℝ))
    (∑ k, (q k/c k)*(D*I k-c k*M k*(D*m+2*(k.val:ℝ)*g))) =
      D*((∑ k,(q k/c k)*I k)-g) := by
  intro D M
  have hTerm (k:Fin (r+1)) : 2*(k.val:ℝ)*M k = D*(1-M k) := by
    dsimp only [M,D]
    have hn : 0 < lam+(k.val:ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
    field_simp [hn.ne']; ring
  have hRow (k:Fin (r+1)) : (q k/c k)*(D*I k-c k*M k*(D*m+2*(k.val:ℝ)*g)) =
      D*((q k/c k)*I k) - q k*M k*(D*m) - D*(q k-q k*M k)*g := by
    have hCancel : (q k/c k)*c k=q k := div_mul_cancel₀ _ (hc k)
    calc
      _ = D*((q k/c k)*I k)-((q k/c k)*c k)*M k*(D*m+2*(k.val:ℝ)*g) := by ring
      _ = D*((q k/c k)*I k)-q k*M k*(D*m)-q k*(2*(k.val:ℝ)*M k)*g := by
        rw [hCancel]
        ring
      _ = _ := by rw [hTerm]; ring
  calc
    _ = ∑ k, (D*((q k/c k)*I k)-q k*M k*(D*m)-D*(q k-q k*M k)*g) :=
      Finset.sum_congr rfl (fun k _=>hRow k)
    _ = D*(∑ k,(q k/c k)*I k)-(∑ k,q k*M k)*(D*m)-
        D*((∑ k,q k)-(∑ k,q k*M k))*g := by
      simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    _ = _ := by
      have hOrth' : (∑ k,q k*M k)=0 := hOrth
      rw [hOrth',hSum]
      ring

end TuranConvex
