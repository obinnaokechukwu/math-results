module
public import TuranConvex.Interface
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import all TuranConvex.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth physical cutoffs for a finite off-tip cover -/

public section
open Filter MeasureTheory
open scoped BigOperators Pointwise RealInnerProductSpace Topology
namespace TuranConvex

private theorem offTip_cutoff_telescoping (u : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, u i * ∏ j ∈ Finset.range i, (1-u j)) =
      1 - ∏ i ∈ Finset.range N, (1-u i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,ih]
    ring

/-- An honest finite smooth partition on an actual compact set; there is no
claim of summing to one outside C. Every cutoff has compact topological
support strictly inside its selected original open set. -/
theorem offTip_finite_compact_partition {d n : ℕ} {ι : Type*}
    (C : Set (Ambient d)) (hC : IsCompact C) (U : ι → Set (Ambient d))
    (hU : ∀ i, IsOpen (U i)) (hcover : C ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (p : Fin N → ι) (ψ : Fin N → Ambient d → ℝ),
      (∀ i, ContDiff ℝ (n+1 : ℕ) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ U (p i)) ∧
      ∀ x ∈ C, ∑ i, ψ i x = 1 := by
  classical
  have hpatch (x : C) : ∃ i, (x : Ambient d) ∈ U i :=
    Set.mem_iUnion.mp (hcover x.2)
  choose p₀ hp₀ using hpatch
  have hrad (x : C) : ∃ r : ℝ, 0 < r ∧ Metric.ball (x : Ambient d) r ⊆ U (p₀ x) :=
    Metric.mem_nhds_iff.mp ((hU (p₀ x)).mem_nhds (hp₀ x))
  choose rad hrad₀ hradU using hrad
  let bump (x : C) : ContDiffBump (x : Ambient d) :=
    { rIn := rad x / 4
      rOut := rad x / 2
      rIn_pos := div_pos (hrad₀ x) (by norm_num)
      rIn_lt_rOut := by linarith [hrad₀ x] }
  let innerB (x : C) := Metric.ball (x : Ambient d) (rad x / 4)
  have hcover' : C ⊆ ⋃ x : C, innerB x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (div_pos (hrad₀ ⟨x,hx⟩) (by norm_num))⟩
  obtain ⟨T,hT⟩ := hC.elim_finite_subcover innerB (fun _ ↦ Metric.isOpen_ball) hcover'
  let J := {x : C // x ∈ T}
  let N := Fintype.card J
  let e : Fin N ≃ J := (Fintype.equivFin J).symm
  let cent (i : Fin N) : C := (e i).1
  let bf (k : ℕ) (x : Ambient d) : ℝ := if h : k<N then bump (cent ⟨k,h⟩) x else 0
  let wf (k : ℕ) (x : Ambient d) : ℝ := bf k x * ∏ r ∈ Finset.range k, (1-bf r x)
  let p (i : Fin N) := p₀ (cent i)
  let ψ (i : Fin N) : Ambient d → ℝ := wf i.1
  have hb (i : Fin N) : bf i.1 = bump (cent i) := by
    funext x
    exact dite_eq_left i.2
  have hbs (k : ℕ) : ContDiff ℝ (n+1 : ℕ) (bf k) := by
    by_cases hk : k<N
    · have he : bf k = bump (cent ⟨k,hk⟩) := funext fun x ↦ dite_eq_left hk
      rw [he]
      exact (bump (cent ⟨k,hk⟩)).contDiff
    · have he : bf k = (fun _ ↦ 0) := funext fun x ↦ dite_eq_right hk
      rw [he]; exact contDiff_const
  refine ⟨N,p,ψ,?_,?_⟩
  · intro i
    have hdiff : ContDiff ℝ (n+1 : ℕ) (ψ i) :=
      (hbs i.1).mul (contDiff_prod fun j _ ↦ contDiff_const.sub (hbs j))
    have hbf (x : Ambient d) (hx : x ∉ Function.support (bump (cent i))) : ψ i x = 0 := by
      change (bf i.1 x) * _ = 0
      have hzero : bump (cent i) x = 0 := not_not.mp (fun h ↦ hx (Function.mem_support.mpr h))
      rw [hb i,hzero,zero_mul]
    have hsup : tsupport (ψ i) ⊆ tsupport (bump (cent i) : Ambient d → ℝ) :=
      closure_mono (fun x hx ↦ by
        by_contra hh
        exact (Function.mem_support.mp hx) (hbf x hh))
    have hcB : IsCompact (tsupport (bump (cent i) : Ambient d → ℝ)) := (bump (cent i)).hasCompactSupport
    refine ⟨hdiff,hcB.of_isClosed_subset (isClosed_tsupport _) hsup,hsup.trans ?_⟩
    intro x hx
    apply hradU (cent i)
    rw [(bump (cent i)).tsupport_eq] at hx
    have hrOut : (bump (cent i)).rOut < rad (cent i) := by
      change rad (cent i) / 2 < rad (cent i)
      exact half_lt_self (hrad₀ (cent i))
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hrOut)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hT hx)
    obtain ⟨hiT,hxi⟩ := Set.mem_iUnion.mp hi
    let j := e.symm ⟨i,hiT⟩
    have hej : cent j = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hiT⟩)
    have hb1 : bf j.1 x = 1 := by
      rw [hb j,hej]
      exact (bump i).one_of_mem_closedBall (Metric.ball_subset_closedBall hxi)
    have hzprod : (∏ i ∈ Finset.range N, (1-bf i x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr j.2) (by rw [hb1,sub_self])
    calc
      (∑ i : Fin N, ψ i x) = ∑ i ∈ Finset.range N, wf i x :=
        Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ wf i x) N
      _ = 1 := (offTip_cutoff_telescoping (fun i ↦ bf i x) N).trans (by rw [hzprod,sub_zero])

/-- Only the part of K meeting the actual cutoff support needs the partition
identity. The localized indicator equality is pointwise on actual space. -/
theorem offTip_indicator_cutoff_partition {d N : ℕ}
    (K : Set (Ambient d)) (χ : Ambient d → ℝ) (ψ : Fin N → Ambient d → ℝ)
    (hpart : ∀ x ∈ K ∩ tsupport χ, ∑ i, ψ i x = 1) :
    (fun x ↦ bodyIndicator K x * (χ x : ℂ)) =
      (fun x ↦ ∑ i, bodyIndicator K x * ((χ x * ψ i x : ℝ) : ℂ)) := by
  classical
  funext x
  by_cases hx : x ∈ K
  · by_cases hχ : χ x = 0
    · simp [hχ]
    have hc : x ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hχ)
    have h1 := hpart x ⟨hx,hc⟩
    simp_rw [Complex.ofReal_mul, ← mul_assoc]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, h1, Complex.ofReal_one, mul_one]
  · simp [bodyIndicator,hx]

end TuranConvex
