module
public import Erdos1189.DensitySynchronized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem incrementFraction_strict (v:I→ℕ) (i:I) (j k:Fin (v i)) (h:j<k) :
    incrementFraction v ⟨i,j⟩<incrementFraction v ⟨i,k⟩ := by
  unfold incrementFraction
  have hv:0<(v i:ℝ):=by exact_mod_cast (show 0<v i from (Nat.zero_le _).trans_lt j.isLt)
  apply (div_lt_div_iff_of_pos_right hv).mpr
  have hj:(j.val:ℝ)<k.val:=by exact_mod_cast h
  linarith

omit [Fintype I] in
/-- The chosen count in each original type lies within one of the
same next-step fraction. Ties are harmless and zero fibers are exact. -/
theorem synchronized_fraction_error (v:I→ℕ) (P:Finset (DensityIncrement v))
    (e:DensityIncrement v) (_he:e∉P) (hP:SynchronizedPrefix v P)
    (hleft:∀ a∈P,incrementFraction v a≤incrementFraction v e)
    (hright:∀ a:DensityIncrement v,a∉P→incrementFraction v e≤incrementFraction v a)
    (i:I) : |(synchronizedCount v P i:ℝ)-incrementFraction v e*(v i:ℝ)|≤1 := by
  classical
  let F:Finset (Fin (v i)):=univ.filter (fun j=>Sigma.mk i j∈P)
  let u:=F.card
  have hu:u=synchronizedCount v P i:=rfl
  have hUV:u≤v i:=by rw [hu];exact synchronizedCount_le v P i
  have hFrac:=incrementFraction_bounds v e
  have hv0:0≤(v i:ℝ):=by positivity
  have hUpper:(u:ℝ)≤incrementFraction v e*(v i:ℝ):=by
    by_cases hu0:u=0
    · rw [hu0,Nat.cast_zero]; exact mul_nonneg hFrac.1.le hv0
    · let j:Fin (v i):=⟨u-1,by omega⟩
      have hj:Sigma.mk i j∈P:=by
        by_contra hn
        have hsub:F⊆Iio j:=by
          intro a ha
          have haP:Sigma.mk i a∈P:=(mem_filter.mp ha).2
          have hf:=hP ⟨i,a⟩ haP ⟨i,j⟩ hn
          apply mem_Iio.mpr
          by_contra! h
          rcases lt_or_eq_of_le h with hl|heq
          · exact (not_lt_of_ge hf) (incrementFraction_strict v i j a hl)
          · subst a;exact hn haP
        have hh:=card_le_card hsub
        rw [Fin.card_Iio] at hh
        change u≤u-1 at hh
        omega
      have hh:=hleft ⟨i,j⟩ hj
      unfold incrementFraction at hh ⊢
      have hv:0<(v i:ℝ):=by exact_mod_cast (show 0<v i by omega)
      have hh':(u:ℝ)/(v i:ℝ)≤((e.2.val:ℝ)+1)/(v e.1:ℝ):=by
        have hj':(j.val:ℝ)+1=(u:ℝ):=by
          change ((u-1:ℕ):ℝ)+1=(u:ℝ)
          rw [Nat.cast_sub (by omega),Nat.cast_one];ring
        rwa [hj'] at hh
      exact (div_le_iff₀ hv).mp hh'
  have hLower:incrementFraction v e*(v i:ℝ)≤(u:ℝ)+1:=by
    by_cases hfull:u=v i
    · rw [hfull]
      nlinarith [mul_le_mul_of_nonneg_right hFrac.2 hv0]
    · let j:Fin (v i):=⟨u,by omega⟩
      have hj:Sigma.mk i j∉P:=by
        intro hn
        have hsub:Iic j⊆F:=by
          intro a ha
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          by_contra haP
          have hf:=hP ⟨i,j⟩ hn ⟨i,a⟩ haP
          rcases lt_or_eq_of_le (mem_Iic.mp ha) with hl|heq
          · exact (not_lt_of_ge hf) (incrementFraction_strict v i a j hl)
          · subst a;exact haP hn
        have hh:=card_le_card hsub
        rw [Fin.card_Iic] at hh
        change u+1≤u at hh
        omega
      have hh:=hright ⟨i,j⟩ hj
      unfold incrementFraction at hh
      have hv:0<(v i:ℝ):=by exact_mod_cast (show 0<v i by omega)
      exact (le_div_iff₀ hv).mp hh
  rw [←hu]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos1189
