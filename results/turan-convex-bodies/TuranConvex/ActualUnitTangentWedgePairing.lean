module
public import TuranConvex.FiniteRotationContractions
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Actual Euclidean tangent-vector rotation wedges contract to twice
their inner product on the unit sphere, where the ordered off-diagonal
coordinate pairs are counted. The polynomial Casimir integral proof
uses this actual vector identity at each sphere point. -/
public theorem actual_unit_tangent_wedge_pairing
    (d:ℕ) (x G H : EuclideanSpace ℝ (Fin d))
    (hx:‖x‖=1) (hG:inner ℝ G x=0) (hH:inner ℝ H x=0) :
    (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,
      (x j*G i-x i*G j)*(x j*H i-x i*H j))=2*inner ℝ G H := by
  let W := fun i j:Fin d=>(x j*G i-x i*G j)*(x j*H i-x i*H j)
  have hU := real_inner_self_eq_norm_sq x
  rw [PiLp.inner_apply,hx,one_pow] at hU
  have hUnit : (∑ i:Fin d,(x i)^2)=1 := by simpa only [Real.inner_apply,pow_two] using hU
  have hg : (∑ i:Fin d,x i*G i)=0 := by
    rw [real_inner_comm x G,PiLp.inner_apply] at hG
    simpa only [Real.inner_apply] using hG
  have hh : (∑ i:Fin d,x i*H i)=0 := by
    rw [real_inner_comm x H,PiLp.inner_apply] at hH
    simpa only [Real.inner_apply] using hH
  have hC (i:Fin d) : (∑ j∈(Finset.univ : Finset (Fin d)).erase i,W i j)=∑ j:Fin d,W i j := by
    have h0 : W i i=0 := by simp [W]
    rw [← Finset.sum_erase_add Finset.univ (W i) (Finset.mem_univ i),h0,add_zero]
  change (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,W i j)=_
  simp_rw [hC]
  have hSign : (∑ i:Fin d,∑ j:Fin d,W i j)=
      ∑ i:Fin d,∑ j:Fin d,(x i*G j-x j*G i)*(x i*H j-x j*H i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W]
    ring
  rw [hSign,finite_rotation_wedge_pairing (fun i=>x i) (fun i=>G i) (fun i=>H i),
    hUnit,hg,hh,PiLp.inner_apply]
  simp only [Real.inner_apply,one_mul,zero_mul,sub_zero]

end TuranConvex
