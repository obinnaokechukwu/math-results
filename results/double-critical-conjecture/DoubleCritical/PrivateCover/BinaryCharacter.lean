module

public import DoubleCritical.PrivateCover.Hyperplane

/-!
# Binary hyperplane functionals and two-slice image geometry

Source Lemma 3.1, pair forbidden fibers. Construct the actual binary
linear functional with the given hyperplane as its kernel. The unique
other coset has value one. The scaled characteristic of the cubic
image gives the exact affine equation, not an assumed functional.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

noncomputable def hyperplaneCharacter (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) : K →ₗ[ZMod 2] ZMod 2 := by
  classical
  refine { toFun := fun x => if x∈T then 0 else 1
           map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (if x+y∈T then 0 else (1:ZMod 2)) =
      (if x∈T then 0 else 1)+(if y∈T then 0 else 1)
    by_cases hx : x∈T
    · by_cases hy : y∈T
      · simp [hx,hy,T.add_mem hx hy]
      · have hs : x+y∉T := by
          intro hm
          have h := T.sub_mem hm hx
          have he : x+y-x=y := by ring
          exact hy (he ▸ h)
        simp [hx,hy,hs]
    · by_cases hy : y∈T
      · have hs : x+y∉T := by
          intro hm
          have h := T.sub_mem hm hy
          have he : x+y-y=x := by ring
          exact hx (he ▸ h)
        simp [hx,hy,hs]
      · have hx1 := (hyperplane_two_cosets T hcodim h1 x).resolve_left hx
        have hy1 := (hyperplane_two_cosets T hcodim h1 y).resolve_left hy
        have hsum := T.add_mem hx1 hy1
        have he : (x+1)+(y+1)=x+y := by
          calc (x+1)+(y+1)=x+y+(1+1) := by ring
               _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]
        have hs : x+y∈T := he ▸ hsum
        simp [hx,hy,hs,CharTwo.add_self_eq_zero]
  · intro r x
    rcases binary_scalar_cases r with rfl | rfl
    · simp
    · simp

theorem hyperplaneCharacter_zero_iff (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) :
    hyperplaneCharacter T hcodim h1 x=0 ↔ x∈T := by
  classical
  change (if x∈T then 0 else (1:ZMod 2))=0 ↔ _
  by_cases h:x∈T <;> simp [h]

theorem hyperplaneCharacter_one_iff (T : Submodule (ZMod 2) K)
    (hcodim : Module.finrank (ZMod 2) T+1=Module.finrank (ZMod 2) K)
    (h1 : (1:K)∉T) (x : K) :
    hyperplaneCharacter T hcodim h1 x=1 ↔ x∉T := by
  classical
  change (if x∈T then 0 else (1:ZMod 2))=1 ↔ _
  by_cases h:x∈T <;> simp [h]

/-- Character of the scaled square-plus hyperplane c³T. -/
noncomputable def cubicCharacter
    (hCube : Function.Injective (fun x:K => x^3)) (c : K) :
    K →ₗ[ZMod 2] ZMod 2 :=
  (hyperplaneCharacter (LinearMap.range (squarePlus (K:=K)))
    squarePlus_range_finrank (one_not_mem_squarePlus_range hCube)).comp
      (scaleLinear ((c^3)⁻¹))

theorem cubicCharacter_zero_iff
    (hCube : Function.Injective (fun x:K => x^3)) (c x : K) :
    cubicCharacter hCube c x=0 ↔ x/c^3∈LinearMap.range (squarePlus (K:=K)) := by
  unfold cubicCharacter
  rw [LinearMap.comp_apply,hyperplaneCharacter_zero_iff]
  change (c^3)⁻¹*x∈_ ↔ x/c^3∈_
  rw [div_eq_mul_inv,mul_comm x]

theorem cubicCharacter_one_iff
    (hCube : Function.Injective (fun x:K => x^3)) (c x : K) :
    cubicCharacter hCube c x=1 ↔ x/c^3∉LinearMap.range (squarePlus (K:=K)) := by
  unfold cubicCharacter
  rw [LinearMap.comp_apply,hyperplaneCharacter_one_iff]
  change (c^3)⁻¹*x∉_ ↔ x/c^3∉_
  rw [div_eq_mul_inv,mul_comm x]

theorem cubicCharacter_nonzero
    (hCube : Function.Injective (fun x:K => x^3)) (c : K) (hc : c≠0) :
    cubicCharacter hCube c (c^3)=1 := by
  apply (cubicCharacter_one_iff hCube c _).mpr
  rw [div_self (pow_ne_zero 3 hc)]
  exact one_not_mem_squarePlus_range hCube

theorem cubicCharacter_distinct
    (hCube : Function.Injective (fun x:K => x^3)) (c d : K)
    (hc : c≠0) (hd : d≠0) (hcd : c≠d) :
    cubicCharacter hCube c≠cubicCharacter hCube d := by
  intro he
  apply hcd
  apply cubic_hyperplane_directions hCube c d hc hd
  intro x
  rw [← cubicCharacter_zero_iff hCube c x,← cubicCharacter_zero_iff hCube d x,he]

/-- Exact image of the desired fiber, as the nonzero level of the
corresponding scaled functional. -/
theorem carrier_image_level
    (hCube : Function.Injective (fun x:K => x^3)) (u v : K) (hc : u+v≠0) :
    carrier u '' fiber v = {x | cubicCharacter hCube (u+v) x=1} := by
  rw [carrier_fiber_image u v hc]
  ext x
  change (∃ z : K,x=(u+v)^3*(1+z^2+z)) ↔ cubicCharacter hCube (u+v) x=1
  rw [cubicCharacter_one_iff]
  let T := LinearMap.range (squarePlus (K:=K))
  constructor
  · rintro ⟨z,rfl⟩ hx
    change (u+v)^3*(1+z^2+z)/(u+v)^3∈T at hx
    have he : (u+v)^3*(1+z^2+z)/(u+v)^3=1+z^2+z := by field_simp [hc]
    rw [he,add_assoc] at hx
    have hz : z^2+z∈T := ⟨z,rfl⟩
    have h1 := T.sub_mem hx hz
    have hone : 1+(z^2+z)-(z^2+z)=1 := by ring
    exact one_not_mem_squarePlus_range hCube (hone ▸ h1)
  · intro hx
    have hcoset := (hyperplane_two_cosets T squarePlus_range_finrank
      (one_not_mem_squarePlus_range hCube) (x/(u+v)^3)).resolve_left hx
    obtain ⟨z,hz⟩ := hcoset
    change z^2+z=x/(u+v)^3+1 at hz
    have hz' : 1+(z^2+z)=x/(u+v)^3 := by
      rw [hz,add_comm (x/(u+v)^3) 1,CharTwo.add_cancel_left]
    refine ⟨z,?_⟩
    calc x=(u+v)^3*(x/(u+v)^3) := by field_simp [hc]
         _=(u+v)^3*(1+(z^2+z)) := by rw [hz']
         _=_ := by rw [add_assoc]

/-- The sum of λ(L_u) and λ(L_w) is constantly one, as the manuscript
requires, with λ the actual cubic character for c=u+w. -/
theorem carrier_two_slices
    (hCube : Function.Injective (fun x:K => x^3)) (u w : K) (hc : u+w≠0)
    (p : K×K) :
    cubicCharacter hCube (u+w) (carrier u p) +
      cubicCharacter hCube (u+w) (carrier w p)=1 := by
  let q : K×K := (p.1,(p.1+w)^3+p.1^3)
  have hq : q∈fiber w := fiber_point w p.1
  have hq0 : carrier w q=0 := hq
  have he : carrier u p+carrier w p=carrier u q := by
    calc
      carrier u p+carrier w p=(p.1+u)^3+(p.1+w)^3 := carrier_pair_sum _ _ _
      _=carrier u q+carrier w q := (carrier_pair_sum u w q).symm
      _=carrier u q := by rw [hq0,add_zero]
  rw [← map_add,he]
  have him : carrier u q∈carrier u '' fiber w := ⟨q,hq,rfl⟩
  rw [carrier_image_level hCube u w hc] at him
  exact him

omit [CharP K 2] [FiniteDimensional (ZMod 2) K] in
/-- Restriction of one distinct nonzero binary functional to the kernel
of another is nonzero. An actual witness of its level one is produced. -/
theorem restrict_distinct_character
    (lam μ : K →ₗ[ZMod 2] ZMod 2) (hne : lam≠μ)
    (hμ : ∃ x, μ x=1) :
    ∃ x : LinearMap.ker lam, μ x.val=1 := by
  by_contra h
  have hv (x : K) (hx : lam x=0) : μ x=0 := by
    rcases binary_scalar_cases (μ x) with h0|h1
    · exact h0
    · exact (h ⟨⟨x,LinearMap.mem_ker.mpr hx⟩,h1⟩).elim
  obtain ⟨r,hr⟩ := hμ
  have hlamr : lam r=1 := by
    rcases binary_scalar_cases (lam r) with h0|h1
    · exact (zero_ne_one ((hv r h0).symm.trans hr)).elim
    · exact h1
  apply hne
  ext x
  rcases binary_scalar_cases (lam x) with h0|h1
  · exact h0.trans (hv x h0).symm
  · have hker : lam (x+r)=0 := by rw [map_add,h1,hlamr,CharTwo.add_self_eq_zero]
    have hh := hv (x+r) hker
    rw [map_add,hr] at hh
    exact h1.trans (CharTwo.add_eq_zero.mp hh).symm

end DoubleCritical.PrivateCover
