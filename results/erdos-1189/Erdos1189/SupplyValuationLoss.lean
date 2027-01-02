module
public import Erdos1189.SupplyMultipleLoss
public import Erdos1189.SupplySmoothWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem primeValuation_le_bound {X n p:ℕ} (hp:p.Prime) (hn:n≤X) :
    n.factorization p≤X := by
  have hh:=Nat.mul_factorization_le (n:=n) (p:=p)
  have h1:n.factorization p≤p*n.factorization p:=by
    simpa using Nat.mul_le_mul_right (n.factorization p) (show 1≤p from hp.one_le)
  exact h1.trans (hh.trans hn)

theorem primeValuation_sum_indicator {X n p:ℕ} (hp:p.Prime) (hn0:0<n) (hn:n≤X) :
    (n.factorization p:ℝ)=∑ j∈Icc 1 X,if p^j∣n then 1 else 0 := by
  classical
  have he:(Icc 1 X).filter (fun j=>p^j∣n)=Icc 1 (n.factorization p):=by
    ext j
    rw [mem_filter,mem_Icc,mem_Icc,hp.pow_dvd_iff_le_factorization hn0.ne']
    have h:=primeValuation_le_bound hp hn
    omega
  rw [←sum_filter,he,sum_const,Nat.card_Icc,Nat.add_sub_cancel_right,nsmul_eq_mul,mul_one]

theorem valuation_geometric_bound (p m:ℕ) (hp:2≤p) :
    (∑ j∈Icc 1 m,1/((p:ℝ)^j))≤1/((p:ℝ)-1) := by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:0<(p:ℝ):=by linarith
  have ha:0≤(p:ℝ)⁻¹:=by positivity
  have hlt:(p:ℝ)⁻¹<1:=by rw [←one_div];exact (div_lt_iff₀ hp0).mpr (by linarith)
  have hshift:(∑ j∈Icc 1 m,1/((p:ℝ)^j))=
      (p:ℝ)⁻¹*(∑ i:Fin m,((p:ℝ)⁻¹)^i.val):=by
    rw [Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    symm
    refine sum_bij (i:=fun j _=>j+1) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_Icc.mpr ⟨by omega,by have hh:=mem_range.mp hj;omega⟩
    · intro i hi j hj he
      omega
    · intro j hj
      obtain ⟨h1,h2⟩:=mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro j hj
      rw [one_div,←inv_pow,pow_succ']
  rw [hshift]
  calc
    _ ≤ (p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)⁻¹:=
      mul_le_mul_of_nonneg_left (finiteGeom_le_euler _ ha hlt m) ha
    _ = _ := by field_simp

/-- Actual weighted valuation estimate for any nonnegative weight with
proved divisibility class bounds. This single identity applies both
to count loss and harmonic loss in the supply proof. -/
theorem supply_weighted_valuation (X:ℕ) (T P:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X) (hP:∀ p∈P,p.Prime)
    (w:ℕ→ℝ) (B:ℝ) (hB:0≤B) (_hw:∀ n∈T,0≤w n)
    (hMultiple:∀ d:ℕ,0<d→(∑ n∈T.filter (fun n=>d∣n),w n)≤B/(d:ℝ)) :
    (∑ n∈T,w n*(∑ p∈P,Real.log (p:ℝ)*(n.factorization p:ℝ)))≤
      B*(∑ p∈P,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  classical
  have hval (p:ℕ) (hp:p∈P) :
      (∑ n∈T,w n*(n.factorization p:ℝ))≤B/((p:ℝ)-1) := by
    have hp0:0<p:=(hP p hp).pos
    have hEq:(∑ n∈T,w n*(n.factorization p:ℝ))=
        ∑ j∈Icc 1 X,∑ n∈T.filter (fun n=>p^j∣n),w n := by
      calc
        _ = ∑ n∈T,∑ j∈Icc 1 X, w n*(if p^j∣n then 1 else 0) := by
          apply sum_congr rfl
          intro n hn
          rw [primeValuation_sum_indicator (hP p hp) (hT n hn).1 (hT n hn).2,mul_sum]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro j hj
          simp only [mul_ite,mul_one,mul_zero,←sum_filter]
    rw [hEq]
    calc
      _ ≤ ∑ j∈Icc 1 X,B/((p^j:ℕ):ℝ) :=
        sum_le_sum (fun j _=>hMultiple (p^j) (Nat.pow_pos hp0))
      _ = B*(∑ j∈Icc 1 X,1/((p:ℝ)^j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [Nat.cast_pow,mul_one_div]
      _ ≤ _ := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (valuation_geometric_bound p X (hP p hp).two_le) hB
  calc
    _ = ∑ p∈P,Real.log (p:ℝ)*(∑ n∈T,w n*(n.factorization p:ℝ)) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro n hn
      ring
    _ ≤ ∑ p∈P,Real.log (p:ℝ)*(B/((p:ℝ)-1)) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hval p hp) (Real.log_natCast_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring

theorem supply_count_valuation (X:ℕ) (T P:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X) (hP:∀ p∈P,p.Prime) :
    (∑ n∈T,∑ p∈P,Real.log (p:ℝ)*(n.factorization p:ℝ))≤
      (X:ℝ)*(∑ p∈P,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  have h := supply_weighted_valuation X T P hT hP (fun _=>1) (X:ℝ) (by positivity)
    (fun _ _=>by norm_num) (by
      intro d hd
      have hsub:T.filter (fun n=>d∣n)⊆largeMultiples X d:=by
        intro n hn
        have hh:=mem_filter.mp hn
        exact (mem_largeMultiples hd).mpr ⟨(hT n hh.1).1,(hT n hh.1).2,hh.2⟩
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (show ((T.filter (fun n=>d∣n)).card:ℝ)≤((largeMultiples X d).card:ℝ)
        by exact_mod_cast card_le_card hsub).trans (largeMultiples_card_real hd))
  simpa only [one_mul] using h

theorem supply_mass_valuation (X:ℕ) (T P:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X) (hP:∀ p∈P,p.Prime) :
    (∑ n∈T,(1/(n:ℝ))*(∑ p∈P,Real.log (p:ℝ)*(n.factorization p:ℝ)))≤
      cutoffHarmonic X*(∑ p∈P,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  have h:=supply_weighted_valuation X T P hT hP (fun n=>1/(n:ℝ)) (cutoffHarmonic X)
    (sum_nonneg (fun _ _=>by positivity)) (fun _ _=>by positivity) (by
      intro d hd
      have hsub:T.filter (fun n=>d∣n)⊆largeMultiples X d:=by
        intro n hn
        have hh:=mem_filter.mp hn
        exact (mem_largeMultiples hd).mpr ⟨(hT n hh.1).1,(hT n hh.1).2,hh.2⟩
      exact (reciprocalMass_mono hsub).trans (largeMultiples_mass_upper hd))
  exact h

end Erdos1189
