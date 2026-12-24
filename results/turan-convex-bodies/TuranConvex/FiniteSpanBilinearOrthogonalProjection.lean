module
public import Mathlib.LinearAlgebra.Span.Basic

namespace TuranConvex

/-- Finite span orthogonal projection for an anisotropic bilinear form.
No completeness, Hilbert-space instance, or choice of an independent generating
set is required. -/
public theorem finite_span_bilinear_orthogonal_projection
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)
    (hAniso : ∀ u : V, u ≠ 0 → B u u ≠ 0)
    (s : Finset V) (x : V) :
    ∃ y ∈ Submodule.span F (↑s : Set V),
      ∀ v ∈ Submodule.span F (↑s : Set V), B (x-y) v = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro v hv
    have hzero : v = 0 := by simpa only [Finset.coe_empty, Submodule.span_empty,
      Submodule.mem_bot] using hv
    rw [hzero, map_zero]
  | @insert a s _ha ih =>
    let S := Submodule.span F (↑s : Set V)
    let T := Submodule.span F (↑(insert a s) : Set V)
    obtain ⟨y, hy, hyorth⟩ := ih x
    obtain ⟨w, hw, hworth⟩ := ih a
    have hST : S ≤ T := Submodule.span_mono (by
      intro z hz
      exact Finset.mem_insert_of_mem hz)
    have haT : a ∈ T := Submodule.subset_span (Finset.mem_insert_self a s)
    let u := a-w
    have huT : u ∈ T := T.sub_mem haT (hST hw)
    have huorth (v : V) (hv : v ∈ S) : B u v = 0 := hworth v hv
    have horthBasis (r : V) (hr : ∀ v ∈ S, B r v = 0)
        (haorth : B r a = 0) : ∀ v ∈ T, B r v = 0 := by
      intro v hv
      have hv' : v ∈ Submodule.span F (insert a (↑s : Set V)) := by
        simpa only [T, Finset.coe_insert] using hv
      obtain ⟨c,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hv'
      rw [map_add, map_smul, smul_eq_mul, haorth, hr z hz, mul_zero, add_zero]
    by_cases hu : u = 0
    · have haS : a ∈ S := by
        have eq : a = w := sub_eq_zero.mp hu
        rw [eq]
        exact hw
      exact ⟨y, hST hy, horthBasis (x-y) hyorth (hyorth a haS)⟩
    · let t := B (x-y) u / B u u
      have ht : t * B u u = B (x-y) u := div_mul_cancel₀ _ (hAniso u hu)
      have hyT : y + t • u ∈ T := T.add_mem (hST hy) (T.smul_mem t huT)
      let r := x-(y+t•u)
      have hrEq : r = (x-y)-t•u := by
        dsimp only [r]
        rw [sub_sub]
      have hr (v : V) (hv : v ∈ S) : B r v = 0 := by
        rw [hrEq, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hyorth v hv, huorth v hv, mul_zero, sub_zero]
      have hru : B r u = 0 := by
        have hMap : B r = B (x-y)-t•B u := by
          rw [hrEq,map_sub,map_smul]
        calc
          B r u = B (x-y) u-t*B u u := by rw [hMap]; rfl
          _ = 0 := by rw [ht,sub_self]
      have haEq : a = u+w := by dsimp only [u]; rw [sub_add_cancel]
      have hra : B r a = 0 := by rw [haEq, map_add, hru, hr w hw, zero_add]
      exact ⟨y+t•u, hyT, horthBasis r hr hra⟩

end TuranConvex
