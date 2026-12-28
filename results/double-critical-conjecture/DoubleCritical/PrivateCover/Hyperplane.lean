module

public import DoubleCritical.PrivateCover.Carrier
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Binary hyperplane directions and actual singleton private-flat cover

Lemma 3.1, equation (4) and following single-forbidden-fiber proof.
A short alternate proof of the manuscript scalar-stabilizer orbit
argument uses the two cosets of a binary codimension-one subspace.
A scalar preserving that subspace also preserves its unique other coset;
then multiplication by c+1 has image in the subspace, forcing c=1.
This proves exactly the same stabilizer assertion, without a new premise.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover
open Submodule

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

omit [CharP K 2] in
/-- A codimension-one subspace together with a vector outside it spans
the full space. -/
theorem hyperplane_sup_line (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (a : K) (ha : a∉T) :
    T ⊔ Submodule.span (ZMod 2) ({a}:Set K)=⊤ := by
  let S := T ⊔ Submodule.span (ZMod 2) ({a}:Set K)
  have haS : a∈S := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hTS : T<S := lt_of_le_of_ne le_sup_left (fun h => ha (h.symm ▸ haS))
  have hlt := Submodule.finrank_lt_finrank_of_lt hTS
  have hle := Submodule.finrank_le S
  change S = ⊤
  exact Submodule.eq_top_of_finrank_eq (S := S) (by omega)

/-- The two cosets of a binary hyperplane with 1 outside it. -/
theorem hyperplane_two_cosets (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) : x∈T ∨ x+1∈T := by
  have htop := hyperplane_sup_line T hcodim 1 h1
  have hx : x∈T ⊔ Submodule.span (ZMod 2) ({1}:Set K) := by rw [htop]; trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rcases binary_scalar_cases r with rfl | rfl
  · left
    rw [zero_smul,add_zero] at hab
    exact hab ▸ ha
  · right
    rw [one_smul] at hab
    rw [← hab,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact ha

/-- Only multiplication by 1 stabilizes such a hyperplane. This supplies
the exact stabilizer step used to distinguish the directions in (4). -/
theorem binary_hyperplane_scalar_stabilizer (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (c : K)
    (hc : ∀ x : K, c*x∈T ↔ x∈T) : c=1 := by
  by_contra hne
  have hc1 : c+1≠0 := fun h => hne (CharTwo.add_eq_zero.mp h)
  have hall (x : K) : (c+1)*x∈T := by
    rw [add_mul,one_mul]
    by_cases hx : x∈T
    · exact T.add_mem ((hc x).mpr hx) hx
    · have hcx : c*x∉T := fun h => hx ((hc x).mp h)
      have hx1 := (hyperplane_two_cosets T hcodim h1 x).resolve_left hx
      have hcx1 := (hyperplane_two_cosets T hcodim h1 (c*x)).resolve_left hcx
      have hh := T.add_mem hcx1 hx1
      have he : (c*x+1)+(x+1)=c*x+x := by
        calc
          (c*x+1)+(x+1)=c*x+x+(1+1) := by ring
          _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
      exact he ▸ hh
  have hh := hall ((c+1)⁻¹)
  rw [mul_inv_cancel₀ hc1] at hh
  exact h1 hh

/-- An affine coset of a binary codimension-one subspace missing the
origin spans the ambient space. -/
theorem hyperplane_coset_spans (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) :
    Submodule.span (ZMod 2) {x:K | ∃ w∈T,x=1+w}=⊤ := by
  let S := Submodule.span (ZMod 2) {x:K | ∃ w∈T,x=1+w}
  have h1S : (1:K)∈S :=
    Submodule.subset_span ⟨0,T.zero_mem,by simp⟩
  have hTS : T≤S := by
    intro w hw
    have hsum : 1+w∈S := Submodule.subset_span ⟨w,hw,rfl⟩
    have h := S.add_mem h1S hsum
    rw [CharTwo.add_cancel_left] at h
    exact h
  have hlt : T<S := lt_of_le_of_ne hTS (fun h => h1 (h.symm ▸ h1S))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := Submodule.finrank_le S
  change S = ⊤
  exact Submodule.eq_top_of_finrank_eq (S := S) (by omega)

/-- Multiplication by a field element is binary-linear. -/
def scaleLinear (c : K) : K →ₗ[ZMod 2] K where
  toFun x := c*x
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [Algebra.smul_def,mul_left_comm]

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in
theorem scaleLinear_surjective (c : K) (hc : c≠0) :
    Function.Surjective (scaleLinear c) := by
  intro x
  refine ⟨c⁻¹*x,?_⟩
  change c*(c⁻¹*x)=x
  rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]

/-- Directions of the images in Eq.(4) are distinct for distinct nonzero
c,d. Equality of scaled subspaces is expressed by literal membership
after division by the scaling element. -/
theorem cubic_hyperplane_directions (hCube : Function.Injective (fun x:K => x^3))
    (c d : K) (hc : c≠0) (hd : d≠0)
    (h : ∀ x : K, x/c^3 ∈ LinearMap.range (squarePlus (K:=K)) ↔
      x/d^3 ∈ LinearMap.range (squarePlus (K:=K))) : c=d := by
  let T := LinearMap.range (squarePlus (K:=K))
  let g := c^3/d^3
  have hpres (x : K) : g*x∈T ↔ x∈T := by
    have hh := h (c^3*x)
    have hleft : (c^3*x)/c^3=x := by field_simp [hc]
    have hright : (c^3*x)/d^3=g*x := by unfold g; rw [div_eq_mul_inv,div_eq_mul_inv]; ring
    rw [hleft,hright] at hh
    exact hh.symm
  have hg := binary_hyperplane_scalar_stabilizer T squarePlus_range_finrank
    (one_not_mem_squarePlus_range hCube) g hpres
  apply hCube
  exact (div_eq_one_iff_eq (pow_ne_zero 3 hd)).mp hg

/-- Each actual image L_u(H_v) spans the ambient binary space. -/
theorem carrier_image_spans (hCube : Function.Injective (fun x:K => x^3))
    (u v : K) (hc : u+v≠0) :
    Submodule.span (ZMod 2) (carrier u '' fiber v)=⊤ := by
  let T := LinearMap.range (squarePlus (K:=K))
  let C : Set K := {x | ∃ w∈T,x=1+w}
  have hC : Submodule.span (ZMod 2) C=⊤ :=
    hyperplane_coset_spans T squarePlus_range_finrank
      (one_not_mem_squarePlus_range hCube)
  let f := scaleLinear ((u+v)^3)
  have hImg : carrier u '' fiber v=f '' C := by
    rw [carrier_fiber_image u v hc]
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨1+(w^2+w),⟨w^2+w,⟨w,rfl⟩,rfl⟩,?_⟩
      change (u+v)^3*(1+(w^2+w))=(u+v)^3*(1+w^2+w)
      rw [add_assoc]
    · rintro ⟨x,⟨w,⟨r,hr⟩,rfl⟩,rfl⟩
      refine ⟨r,?_⟩
      change r^2+r=w at hr
      change (u+v)^3*(1+w)=(u+v)^3*(1+r^2+r)
      rw [← hr,add_assoc]
  rw [hImg,← Submodule.map_span,hC,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (scaleLinear_surjective _ (pow_ne_zero 3 hc))

/-- Basis-coordinate-one region; a genuine private covering flat after
the affine functional codimension proof below in a separate module. -/
def coordinateFlat {ι : Type*} (u : K) (b : Module.Basis ι (ZMod 2) K) (i : ι) :
    Set (K×K) := {p | b.repr (carrier u p) i=1}

/-- The complete singleton forbidden-fiber covering family is obtained
from an actual basis chosen inside L_u(H_v). Every basis coordinate has
a private point in the prescribed H_v, and all points outside H_u are
covered. Both conclusions concern *one common family*. -/
theorem single_fiber_private_cover (hCube : Function.Injective (fun x:K => x^3))
    (u v : K) (hc : u+v≠0) :
    ∃ (I : Set K) (b : Module.Basis I (ZMod 2) K),
      (∀ p : K×K,p∉fiber u ↔ ∃ i:I,p∈coordinateFlat u b i) ∧
      (∀ i:I,∃ p∈fiber v,p∈coordinateFlat u b i ∧
        ∀ k:I,k≠i → p∉coordinateFlat u b k) := by
  classical
  have hspan := carrier_image_spans hCube u v hc
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (carrier u '' fiber v) := hspan.ge
  let b := Module.Basis.ofSpan htop
  refine ⟨_,b,?_,?_⟩
  · intro p
    constructor
    · intro hp
      by_contra h
      have hz (i : _) : b.repr (carrier u p) i=0 := by
        rcases binary_scalar_cases (b.repr (carrier u p) i) with h0|h1
        · exact h0
        · exact (h ⟨i,h1⟩).elim
      have he : b.repr (carrier u p)=b.repr 0 := by
        ext i
        simp [hz i]
      exact hp (b.repr.injective he)
    · rintro ⟨i,hi⟩ hp
      change carrier u p=0 at hp
      change b.repr (carrier u p) i=1 at hi
      rw [hp,map_zero,zero_apply] at hi
      exact zero_ne_one hi
  · intro i
    have hb : b i∈carrier u '' fiber v :=
      Module.Basis.ofSpan_subset htop ⟨i,rfl⟩
    obtain ⟨p,hp,he⟩ := hb
    refine ⟨p,hp,?_,?_⟩
    · change b.repr (carrier u p) i=1
      rw [he,b.repr_self_apply,ite_eq_left rfl]
    · intro k hk hf
      change b.repr (carrier u p) k=1 at hf
      rw [he,b.repr_self_apply,ite_eq_right (Ne.symm hk)] at hf
      exact zero_ne_one hf

end DoubleCritical.PrivateCover
