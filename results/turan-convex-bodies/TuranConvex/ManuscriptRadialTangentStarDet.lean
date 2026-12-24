module
public import Mathlib.LinearAlgebra.Determinant
import TuranConvex.ManuscriptRadialTangentBlockDet

namespace TuranConvex

/-- Exact star-chart determinant with radial cross term retained. No choice of
orthonormal frame is required, and the formula holds without invertibility. -/
public theorem manuscript_radial_tangent_star_det
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (n : E →ₗ[K] K) (ω X : E) (hn : n ω = 1) (L : E →ₗ[K] E)
    (hL : ∀ v : E, n v = 0 → n (L v) = 0) :
    let tangentProj : E →ₗ[K] E := .id - n.smulRight ω
    (L.comp tangentProj + n.smulRight X).det =
      n X * (L.comp tangentProj + n.smulRight ω).det := by
  intro tangentProj
  let V := n.ker
  have hProjZero (x : E) : n (tangentProj x) = 0 := by
    change n (x - n x • ω) = 0
    simp [hn]
  have hProjFix (x : E) (hx : n x = 0) : tangentProj x = x := by
    change x - n x • ω = x
    simp [hx]
  let p : E →ₗ[K] V := tangentProj.codRestrict V fun x => hProjZero x
  have hp (x : E) : (p x : E) = tangentProj x := rfl
  have hn_coord (a : K) (v : V) : n (a • ω + (v : E)) = a := by
    have hv : n (v : E) = 0 := v.property
    simp [hn, hv]
  have hProjCoord (a : K) (v : V) : tangentProj (a • ω + (v : E)) = (v : E) := by
    change a • ω + (v : E) - n (a • ω + (v : E)) • ω = (v : E)
    rw [hn_coord, add_sub_cancel_left]
  let e : E ≃ₗ[K] K × V :=
    { n.prod p with
      invFun := fun z => z.1 • ω + (z.2 : E)
      left_inv := by
        intro x
        change n x • ω + (p x : E) = x
        rw [hp]
        change n x • ω + (x - n x • ω) = x
        rw [add_comm (n x • ω), sub_add_cancel]
      right_inv := by
        rintro ⟨a,v⟩
        apply Prod.ext (hn_coord a v)
        exact Subtype.ext (hProjCoord a v) }
  let M : V →ₗ[K] V := (L.comp n.ker.subtype).codRestrict V
    fun v => hL (v : E) v.property
  have hf (Y : E) : (L.comp tangentProj + n.smulRight Y).det = n Y * M.det := by
    let Q : E →ₗ[K] E := L.comp tangentProj + n.smulRight Y
    let g : K →ₗ[K] V := (LinearMap.id : K →ₗ[K] K).smulRight (p Y)
    have hQ (a : K) (v : V) : Q (a • ω + (v : E)) = L (v : E) + a • Y := by
      change L (tangentProj (a • ω + (v : E))) + n (a • ω + (v : E)) • Y = _
      rw [hn_coord, hProjCoord]
    have hconj : e.conj Q = LinearMap.coprod ((LinearMap.mulLeft K (n Y)).prod g)
        ((0 : V →ₗ[K] K).prod M) := by
      apply LinearMap.ext
      rintro ⟨a,v⟩
      rw [LinearEquiv.conj_apply_apply]
      have hzero : n (L (v : E)) = 0 := hL _ v.property
      apply Prod.ext
      · change n (Q (a • ω + (v : E))) = (n Y) * a + 0
        rw [hQ]
        simp [hzero, mul_comm]
      · apply Subtype.ext
        change (p (Q (a • ω + (v : E))) : E) = (↑((a • p Y : V) + M v) : E)
        rw [hQ]
        change tangentProj (L (v : E) + a • Y) = a • tangentProj Y + L (v : E)
        rw [tangentProj.map_add, tangentProj.map_smul, hProjFix _ hzero, add_comm]
    have hdet : (e.conj Q).det = Q.det := by
      rw [LinearEquiv.conj_apply]
      exact LinearMap.det_conj Q e
    change Q.det = n Y * M.det
    rw [← hdet, hconj]
    exact manuscript_radial_tangent_block_det (n Y) g M
  rw [hf X, hf ω, hn, one_mul]

end TuranConvex
