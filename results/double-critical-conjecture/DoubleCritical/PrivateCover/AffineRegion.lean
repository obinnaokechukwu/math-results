module

public import DoubleCritical.PrivateCover.BinaryCharacter
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Actual affine equation representation of private cover regions

One/two affine equations over ZMod 2, with padding by 0=0, exactly
model the codimension-at-most-two regions of Lemma 3.1. The carrier is
linear plus the constant u³. A nonempty two-equation region is a
translate of the kernel of its two-output linear map, and rank-nullity
gives its codimension bound.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

def carrierLinear (u : K) : (K×K) →ₗ[ZMod 2] K where
  toFun p := p.2+u*p.1^2+u^2*p.1
  map_add' p q := by
    change p.2+q.2+u*(p.1+q.1)^2+u^2*(p.1+q.1)=
      (p.2+u*p.1^2+u^2*p.1)+(q.2+u*q.1^2+u^2*q.1)
    rw [pow_two,CharTwo.add_mul_self]
    ring
  map_smul' r p := by
    rcases binary_scalar_cases r with rfl|rfl <;> simp

omit [FiniteDimensional (ZMod 2) K] in
theorem carrier_decomposition (u : K) (p : K×K) :
    carrier u p=carrierLinear u p+u^3 :=
  carrier_expansion u p

omit [FiniteDimensional (ZMod 2) K] in
theorem carrier_linear_equation (u : K) (ψ : K →ₗ[ZMod 2] ZMod 2)
    (p : K×K) (a : ZMod 2) :
    ψ (carrier u p)=a ↔ (ψ.comp (carrierLinear u)) p=a-ψ (u^3) := by
  rw [carrier_decomposition,map_add,LinearMap.comp_apply,eq_sub_iff_add_eq]

/-- One or two affine equations, padding by the zero functional when
there is only one. Definition does not assume nonempty; actual private
points below supply that property for every used region. -/
def TwoEquationRegion (F : Set (K×K)) : Prop :=
  ∃ (ψ χ : (K×K)→ₗ[ZMod 2] ZMod 2) (a b : ZMod 2),
    F={p | ψ p=a ∧ χ p=b}

omit [CharP K 2] in
theorem twoEquationRegion_coset {F : Set (K×K)} (h : TwoEquationRegion F)
    {p : K×K} (hp : p∈F) :
    ∃ W : Submodule (ZMod 2) (K×K),
      Module.finrank (ZMod 2) (K×K) ≤ Module.finrank (ZMod 2) W+2 ∧
      F={x | x-p∈W} := by
  obtain ⟨ψ,χ,a,b,rfl⟩ := h
  let L := ψ.prod χ
  refine ⟨LinearMap.ker L,?_,?_⟩
  · have hdim := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    have hpair : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2)=2 := by
      simp only [Module.finrank_prod,Module.finrank_self]
    rw [hpair] at hle
    omega
  · ext x
    change (ψ x=a ∧ χ x=b) ↔ x-p∈LinearMap.ker L
    change ψ p=a ∧ χ p=b at hp
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    change (ψ x=a ∧ χ x=b) ↔ (ψ x,χ x)=(ψ p,χ p)
    rw [hp.1,hp.2,Prod.mk.injEq]

omit [FiniteDimensional (ZMod 2) K] in
theorem coordinateFlat_affine {ι : Type*} (u : K)
    (b : Module.Basis ι (ZMod 2) K) (i : ι) : TwoEquationRegion (coordinateFlat u b i) := by
  refine ⟨(b.coord i).comp (carrierLinear u),0,
    1-b.coord i (u^3),0,?_⟩
  ext p
  change b.coord i (carrier u p)=1 ↔
    (b.coord i).comp (carrierLinear u) p=1-b.coord i (u^3) ∧ 0=0
  constructor
  · intro h
    exact ⟨(carrier_linear_equation u (b.coord i) p 1).mp h,rfl⟩
  · intro h
    exact (carrier_linear_equation u (b.coord i) p 1).mpr h.1

/-- Projection onto the actual kernel along a vector of value one. -/
def projectKernel (lam : K →ₗ[ZMod 2] ZMod 2) (r : K) (hr : lam r=1) :
    K →ₗ[ZMod 2] LinearMap.ker lam :=
  (LinearMap.id-lam.smulRight r).codRestrict (LinearMap.ker lam) (by
    intro x
    rw [LinearMap.mem_ker]
    change lam (x-lam x • r)=0
    rw [map_sub,map_smul,hr,smul_eq_mul,mul_one,sub_self])

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in
theorem projectKernel_eq (lam : K→ₗ[ZMod 2] ZMod 2) (r : K) (hr : lam r=1)
    (x : K) (hx : x∈LinearMap.ker lam) :
    projectKernel lam r hr x=⟨x,hx⟩ := by
  apply Subtype.ext
  change x-lam x • r=x
  rw [LinearMap.mem_ker.mp hx,zero_smul,sub_zero]

/-- A coordinate-one region in the actual kernel of the slice character,
viewed back on the full field-product carrier. -/
def sliceFlat {ι : Type*} (u : K) (lam : K→ₗ[ZMod 2] ZMod 2)
    (b : Module.Basis ι (ZMod 2) (LinearMap.ker lam)) (i : ι) : Set (K×K) :=
  {p | ∃ h : carrier u p∈LinearMap.ker lam,
    b.repr ⟨carrier u p,h⟩ i=1}

omit [FiniteDimensional (ZMod 2) K] in
/-- Both defining affine equations of the slice region. -/
theorem sliceFlat_affine {ι : Type*} (u : K) (lam : K→ₗ[ZMod 2] ZMod 2)
    (r : K) (hr : lam r=1)
    (b : Module.Basis ι (ZMod 2) (LinearMap.ker lam)) (i : ι) :
    TwoEquationRegion (sliceFlat u lam b i) := by
  let ν := (b.coord i).comp (projectKernel lam r hr)
  refine ⟨lam.comp (carrierLinear u),ν.comp (carrierLinear u),
    0-lam (u^3),1-ν (u^3),?_⟩
  ext p
  change (∃ hp : carrier u p∈LinearMap.ker lam,
    b.repr ⟨carrier u p,hp⟩ i=1) ↔
    lam.comp (carrierLinear u) p=0-lam (u^3) ∧
      ν.comp (carrierLinear u) p=1-ν (u^3)
  rw [← carrier_linear_equation u lam p 0,← carrier_linear_equation u ν p 1]
  constructor
  · rintro ⟨hp,hcoord⟩
    refine ⟨LinearMap.mem_ker.mp hp,?_⟩
    change b.coord i (projectKernel lam r hr (carrier u p))=1
    rw [projectKernel_eq lam r hr (carrier u p) hp]
    exact hcoord
  · rintro ⟨hp,hcoord⟩
    let hk := LinearMap.mem_ker.mpr hp
    refine ⟨hk,?_⟩
    change b.coord i (projectKernel lam r hr (carrier u p))=1 at hcoord
    rw [projectKernel_eq lam r hr (carrier u p) hk] at hcoord
    exact hcoord

end DoubleCritical.PrivateCover
