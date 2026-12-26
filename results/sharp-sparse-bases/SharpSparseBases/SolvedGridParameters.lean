module
public import SharpSparseBases.SolvedBoxTail
public import SharpSparseBases.WeightedUniformSource

/-! Fixed-weight parameter instance for the actual full solved-table
requests. All scalar range inputs and reciprocal axis caps are proved. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic

noncomputable def solvedFixedParameters (d : ℕ) (N m : ℕ→ℕ) (W : ℝ) : Parameters d :=
  ⟨fun n=>(N n:ℝ),fun n=>(m n:ℝ),fun _=>0,fun _=>W,fun _=>0,fun _ _=>W,fun _=>0⟩

theorem solvedFixedParameters_range {d : ℕ} (N m : ℕ→ℕ) (W Δ : ℝ)
    (hW : 1≤W) (hΔ : 1≤Δ)
    (H : LowerCountingRange (d+2) (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    (solvedFixedParameters d N m W).FixedRange
      (fun _=> (⌈((d+2:ℕ):ℝ)^2*Δ⌉₊:ℝ)) := by
  let P := solvedFixedParameters d N m W
  have Hp := (fixed_weight_range (h:=d+2) (by omega) _ _ H W hW).1
  have hPi (n : ℕ) : P.Pi n=W^(d+1) := by simp [P,solvedFixedParameters,Parameters.Pi]
  have hJ : Tendsto P.J atTop atTop := by
    apply Hp.J_atTop.congr
    intro n
    unfold Parameters.J
    rw [hPi]
    rfl
  have hJsmall : Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0) := by
    apply Hp.J_small.congr
    intro n
    unfold Parameters.J Parameters.L
    rw [hPi]
    rfl
  have hC : 1≤(⌈((d+2:ℕ):ℝ)^2*Δ⌉₊:ℝ) := by
    have hd : (1:ℝ)≤((d+2:ℕ):ℝ) := by exact_mod_cast (show 1≤d+2 by omega)
    exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hΔ).trans (Nat.le_ceil _)
  exact ⟨H.N_atTop,H.m_pos,fun i=>Eventually.of_forall fun _=>⟨hW,le_rfl⟩,
    Eventually.of_forall (fun _=>hW),LogScale.const H.N_atTop (by linarith),
    hJ,hJsmall,Eventually.of_forall (fun _=>hC), tendsto_const_nhds.div_atTop hJ⟩

/-- Product of actual ambient-to-axis ratios. Each ratio is ≥1 and
has exponent zero, so the product simultaneously upper-bounds each
ratio, including with zero intermediate dimensions. -/
noncomputable def solvedAxisCap {d : ℕ} (N : ℕ→ℕ) (Z : ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] (n : ℕ) : ℝ :=
  ∏ i,(N n:ℝ)/Fintype.card (Z n i)

theorem solvedAxisCap_scale {d : ℕ} (N : ℕ→ℕ) (Z : ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,Nonempty (Z n i)]
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hz : ∀ i,Tendsto (fun n=>log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) :
    LogScale (fun n=>(N n:ℝ)) (solvedAxisCap N Z) 0 := by
  have hZi (i : Fin d) : LogScale (fun n=>(N n:ℝ)) (fun n=>(Fintype.card (Z n i):ℝ)) 1 :=
    ⟨Eventually.of_forall fun n=>by
      change 0<(Fintype.card (Z n i):ℝ)
      exact_mod_cast Fintype.card_pos (α:=Z n i),hz i⟩
  have hh (i : Fin d) : LogScale (fun n=>(N n:ℝ)) (fun n=>(N n:ℝ)/Fintype.card (Z n i)) 0 := by
    simpa using (LogScale.self hN).div (hZi i)
  change LogScale (fun n=>(N n:ℝ)) (fun n=>∏ i,(N n:ℝ)/Fintype.card (Z n i)) 0
  simpa only [Finset.sum_const_zero] using LogScale.prod hN (Finset.univ : Finset (Fin d))
    (fun i n=>(N n:ℝ)/Fintype.card (Z n i)) (fun _=>0) (fun i _=>hh i)

theorem solvedAxisCap_bound {d : ℕ} (N : ℕ→ℕ) (Z : ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,Nonempty (Z n i)]
    (n : ℕ) (hN : 0<N n) (hZ : ∀ i,Fintype.card (Z n i)≤N n) :
    ∀ i,1/(Fintype.card (Z n i):ℝ)≤solvedAxisCap N Z n/(N n:ℝ) := by
  intro i
  have hn : 0<(N n:ℝ) := by exact_mod_cast hN
  have hp (j : Fin d) : 0<(Fintype.card (Z n j):ℝ) := by exact_mod_cast Fintype.card_pos (α:=Z n j)
  have h1 (j : Fin d) : 1≤(N n:ℝ)/Fintype.card (Z n j) :=
    (le_div_iff₀ (hp j)).mpr (by simpa using (show (Fintype.card (Z n j):ℝ)≤N n by exact_mod_cast hZ j))
  have hprod : (N n:ℝ)/Fintype.card (Z n i)≤solvedAxisCap N Z n := by
    unfold solvedAxisCap
    have hh := Finset.prod_le_prod_of_subset_of_one_le₀ (f:=fun j : Fin d=>(N n:ℝ)/Fintype.card (Z n j))
      (s:={i}) (t:=Finset.univ) (Finset.subset_univ _) (fun j _=>by positivity) (fun j _ _=>h1 j)
    simpa using hh
  apply (le_div_iff₀ hn).mpr
  simpa [one_div,div_eq_mul_inv,mul_comm] using hprod

end SharpSparseBases
