module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Metric Set Filter
open scoped Topology
namespace TuranConvex

/-- Compactness leaf for the normalized C²→C¹ passage, using a finite
net on the compact domain and bounded finite-dimensional range rather
than importing an unavailable Arzelà–Ascoli object. The same statement
applies to the pair of support and tangent-gradient fields. -/
public theorem manuscript_uniform_lipschitz_fields_subsequence
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [ProperSpace Y] [CompleteSpace Y]
    (F : ℕ → C(X,Y)) (B L : ℝ) (hL : 0 ≤ L)
    (hB : ∀ n x, ‖F n x‖ ≤ B)
    (hLip : ∀ n x y, dist (F n x) (F n y) ≤ L*dist x y) :
    ∃ g : C(X,Y), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 g) := by
  classical
  let A := range F
  have hTot : TotallyBounded A := by
    apply Metric.totallyBounded_of_finite_discretization
    intro ε hε
    let δ := ε/(8*(L+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨U,hUf,hU⟩ := (Metric.totallyBounded_iff.mp (isCompact_univ : IsCompact (univ : Set X)).totallyBounded) δ hδ
    obtain ⟨V,hVf,hV⟩ := (Metric.totallyBounded_iff.mp (isCompact_closedBall (0:Y) B).totallyBounded)
      (ε/8) (by positivity)
    let _ : Fintype U := hUf.fintype
    let _ : Fintype V := hVf.fintype
    have hLip' (f : A) (x y : X) : dist ((f:C(X,Y)) x) ((f:C(X,Y)) y) ≤ L*dist x y := by
      obtain ⟨n,hn⟩ := f.property
      rw [← hn]
      exact hLip n x y
    have hB' (f : A) (x : X) : ‖(f:C(X,Y)) x‖ ≤ B := by
      obtain ⟨n,hn⟩ := f.property
      rw [← hn]
      exact hB n x
    have hChoose (f : A) (u : U) : ∃ v : V, dist ((f:C(X,Y)) (u:X)) (v:Y) < ε/8 := by
      have hx : (f:C(X,Y)) (u:X) ∈ closedBall (0:Y) B := by
        rw [mem_closedBall,dist_zero_right]
        exact hB' f (u:X)
      have hh := hV hx
      obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp hh
      exact ⟨⟨v,hv⟩,hd⟩
    choose label hlabel using hChoose
    refine ⟨U → V,inferInstance,label,?_⟩
    intro f g hfg
    have hδL : L*δ ≤ ε/8 := by
      have hEq : δ*(8*(L+1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [hEq,hδ.le]
    have hNorm : ‖(f:C(X,Y))-(g:C(X,Y))‖ ≤ ε/2 := by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro x
      obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp (hU (mem_univ x))
      let u' : U := ⟨u,hu⟩
      let v := label f u'
      have hv : label g u' = v := congrFun hfg.symm u'
      have h1 := hLip' f x u
      have h2 := hlabel f u'
      have h3 := hlabel g u'
      rw [hv] at h3
      have h4 := hLip' g u x
      rw [dist_comm u x] at h4
      have hxu' : dist x u < δ := hxu
      have h1' : dist ((f:C(X,Y)) x) ((f:C(X,Y)) u) ≤ ε/8 :=
        (h1.trans (mul_le_mul_of_nonneg_left hxu'.le hL)).trans hδL
      have h4' : dist ((g:C(X,Y)) u) ((g:C(X,Y)) x) ≤ ε/8 :=
        (h4.trans (mul_le_mul_of_nonneg_left hxu'.le hL)).trans hδL
      change ‖(f:C(X,Y)) x-(g:C(X,Y)) x‖ ≤ ε/2
      rw [← dist_eq_norm]
      have hd := dist_triangle4 ((f:C(X,Y)) x) ((f:C(X,Y)) u) (v:Y) ((g:C(X,Y)) x)
      have hd' := dist_triangle (v:Y) ((g:C(X,Y)) u) ((g:C(X,Y)) x)
      have hd₃ : dist (v:Y) ((g:C(X,Y)) u) ≤ ε/8 := by
        rw [dist_comm]
        exact h3.le
      linarith only [hd,hd',h1',h2.le,hd₃,h4']
    rw [dist_eq_norm]
    exact hNorm.trans_lt (half_lt_self hε)
  have hComp : IsCompact (closure A) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot.closure,isClosed_closure.isComplete⟩
  obtain ⟨g,_,φ,hφ,hlim⟩ := hComp.tendsto_subseq (fun n => subset_closure ⟨n,rfl⟩)
  exact ⟨g,φ,hφ,hlim⟩

end TuranConvex
