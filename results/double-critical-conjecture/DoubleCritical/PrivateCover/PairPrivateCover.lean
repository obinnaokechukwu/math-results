module

public import DoubleCritical.PrivateCover.AffineRegion

/-! 
# Private point in a prescribed fiber, for either one or two forbidden fibers

The kernel slice is proved to contain a level-one point of the distinct
desired character. Its level-one set spans, so a genuine basis is chosen
there. The two families are then united, and the complementary slice
equation excludes every other-slice region from each private point.
All used regions have at most two binary affine equations and a genuine
private point in the prescribed fiber. Source: Lemma 3.1, paragraph
"A private point in a prescribed fiber."
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] [Finite K]

/-- Over the binary scalar field, the nonzero level of any surjective
linear functional spans the entire source. -/
theorem level_one_spans {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (μ : V→ₗ[ZMod 2] ZMod 2) (hμ : ∃ r,μ r=1) :
    Submodule.span (ZMod 2) {x | μ x=1}=⊤ := by
  obtain ⟨r,hr⟩ := hμ
  let S := Submodule.span (ZMod 2) {x | μ x=1}
  have hrs : r∈S := Submodule.subset_span hr
  apply top_unique
  intro x _
  rcases binary_scalar_cases (μ x) with h0 | h1
  · have hx : x+r∈S := Submodule.subset_span (by
      change μ (x+r)=1
      rw [map_add,h0,hr,zero_add])
    have hh := S.sub_mem hx hrs
    rwa [add_sub_cancel_right] at hh
  · exact Submodule.subset_span h1

/-- A finite family of regions whose union is exactly P, with a private
point in the prescribed fiber in every member. All members are genuine
regions described by at most two affine equations. -/
def AffinePrivateCover (P : Set (K×K)) (v : K)
    (C : Set (Set (K×K))) : Prop :=
  C.Finite ∧
  (∀ F∈C,TwoEquationRegion F) ∧
  (∀ p,p∈P ↔ ∃ F∈C,p∈F) ∧
  (∀ F∈C,∃ p∈fiber v,p∈F ∧ ∀ B∈C,B≠F → p∉B)

/-- Exact singleton-forbidden cover, now with finite family and affine
codimension representation in addition to its private points. -/
theorem single_affine_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u v : K) (hc : u+v≠0) :
    ∃ C : Set (Set (K×K)), AffinePrivateCover (fiber u)ᶜ v C := by
  obtain ⟨I,b,hcover,hprivate⟩ := single_fiber_private_cover hCube u v hc
  let C := Set.range (coordinateFlat u b)
  refine ⟨C,Set.finite_range _,?_,?_,?_⟩
  · rintro F ⟨i,rfl⟩
    exact coordinateFlat_affine u b i
  · intro p
    change p∉fiber u ↔ _
    rw [hcover p]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨coordinateFlat u b i,⟨i,rfl⟩,hi⟩
    · rintro ⟨F,⟨i,rfl⟩,hi⟩
      exact ⟨i,hi⟩
  · rintro F ⟨i,rfl⟩
    obtain ⟨p,hp,hpi,hpi'⟩ := hprivate i
    refine ⟨p,hp,hpi,?_⟩
    rintro B ⟨k,rfl⟩ hne
    exact hpi' k (fun he=>hne (he ▸ rfl))

omit [Finite K] in
/-- Slice λ(L_u)=0, excluding the single forbidden H_u on that slice.
The desired H_v corresponds to the distinct character for u+v.
This produces an actual finite family of affine regions, and private
H_v points, without assuming the required cover. -/
theorem one_slice_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u v : K) (hc : u+v≠0)
    (lam : K→ₗ[ZMod 2] ZMod 2)
    (hlam : ∃ r,lam r=1)
    (hne : lam≠cubicCharacter hCube (u+v)) :
    ∃ C : Set (Set (K×K)), AffinePrivateCover
      {p | lam (carrier u p)=0 ∧ p∉fiber u} v C := by
  classical
  let μ := cubicCharacter hCube (u+v)
  let μ₀ := μ.comp (LinearMap.ker lam).subtype
  obtain ⟨r,hr⟩ := hlam
  obtain ⟨x,hx⟩ := restrict_distinct_character lam μ hne
    ⟨(u+v)^3,cubicCharacter_nonzero hCube _ hc⟩
  have hsp := level_one_spans μ₀ ⟨x,hx⟩
  have htop : ⊤ ≤ Submodule.span (ZMod 2)
      {z : LinearMap.ker lam | μ₀ z=1} := hsp.ge
  let b := Module.Basis.ofSpan htop
  let C := Set.range (sliceFlat u lam b)
  refine ⟨C,Set.finite_range _,?_,?_,?_⟩
  · rintro F ⟨i,rfl⟩
    exact sliceFlat_affine u lam r hr b i
  · intro p
    constructor
    · rintro ⟨hlamp,hup⟩
      let z : LinearMap.ker lam := ⟨carrier u p,LinearMap.mem_ker.mpr hlamp⟩
      have hn : z≠0 := by
        intro h
        exact hup (congrArg Subtype.val h)
      have hi : ∃ i, b.repr z i=1 := by
        by_contra h
        have hz (i : _) : b.repr z i=0 := by
          rcases binary_scalar_cases (b.repr z i) with h0|h1
          · exact h0
          · exact (h ⟨i,h1⟩).elim
        have he : b.repr z=b.repr 0 := by ext i; simp [hz i]
        exact hn (b.repr.injective he)
      obtain ⟨i,hi⟩ := hi
      exact ⟨sliceFlat u lam b i,⟨i,rfl⟩,⟨z.property,hi⟩⟩
    · rintro ⟨F,⟨i,rfl⟩,hp,hcoord⟩
      refine ⟨LinearMap.mem_ker.mp hp,?_⟩
      intro hp0
      have he : (⟨carrier u p,hp⟩ : LinearMap.ker lam)=0 :=
        Subtype.ext hp0
      rw [he,map_zero,zero_apply] at hcoord
      exact zero_ne_one hcoord
  · rintro F ⟨i,rfl⟩
    have hbi : μ₀ (b i)=1 := Module.Basis.ofSpan_subset htop ⟨i,rfl⟩
    have hImg : (b i).val ∈ carrier u '' fiber v := by
      rw [carrier_image_level hCube u v hc]
      exact hbi
    obtain ⟨p,hp,he⟩ := hImg
    have hk : carrier u p∈LinearMap.ker lam := he.symm ▸ (b i).property
    have hbiEq : (⟨carrier u p,hk⟩ : LinearMap.ker lam)=b i := Subtype.ext he
    refine ⟨p,hp,⟨hk,?_⟩,?_⟩
    · rw [hbiEq,b.repr_self_apply,ite_eq_left rfl]
    · rintro B ⟨k,rfl⟩ hneF ⟨hk',hh⟩
      have hik : k≠i := fun he => hneF (he ▸ rfl)
      have hSame : (⟨carrier u p,hk'⟩ : LinearMap.ker lam)=b i := Subtype.ext he
      rw [hSame,b.repr_self_apply,ite_eq_right (Ne.symm hik)] at hh
      exact zero_ne_one hh

omit [Finite K] in
/-- Full two-forbidden-fiber affine private cover. All assumptions are
literal distinct fiber labels and the cube injectivity supplied by C01.
The second family lies in the complementary slice, not an independent
uncontrolled cover. -/
theorem pair_affine_private_cover
    (hCube : Function.Injective (fun x:K=>x^3)) (u w v : K)
    (huw : u≠w) (huv : u≠v) (hwv : w≠v) :
    ∃ C : Set (Set (K×K)),
      AffinePrivateCover (fiber u ∪ fiber w)ᶜ v C := by
  have hc : u+w≠0 := fun h => huw (CharTwo.add_eq_zero.mp h)
  have hcv : u+v≠0 := fun h => huv (CharTwo.add_eq_zero.mp h)
  have hwv' : w+v≠0 := fun h => hwv (CharTwo.add_eq_zero.mp h)
  let lam := cubicCharacter hCube (u+w)
  have hlam : ∃ r,lam r=1 := ⟨(u+w)^3,cubicCharacter_nonzero hCube _ hc⟩
  have hne₀ : lam≠cubicCharacter hCube (u+v) :=
    cubicCharacter_distinct hCube _ _ hc hcv (fun he => hwv (add_left_cancel he))
  have hne₁ : lam≠cubicCharacter hCube (w+v) :=
    cubicCharacter_distinct hCube _ _ hc hwv' (fun he =>
      huv (add_left_cancel (by rwa [add_comm u w] at he)))
  obtain ⟨C₀,hC₀,hA₀,hcov₀,hpriv₀⟩ :=
    one_slice_private_cover hCube u v hcv lam hlam hne₀
  obtain ⟨C₁,hC₁,hA₁,hcov₁,hpriv₁⟩ :=
    one_slice_private_cover hCube w v hwv' lam hlam hne₁
  let P₀ : Set (K×K) := {p | lam (carrier u p)=0 ∧ p∉fiber u}
  let P₁ : Set (K×K) := {p | lam (carrier w p)=0 ∧ p∉fiber w}
  have hsum (p : K×K) : lam (carrier u p)+lam (carrier w p)=1 :=
    carrier_two_slices hCube u w hc p
  have hdis (p : K×K) (h0 : p∈P₀) (h1 : p∈P₁) : False := by
    have h := hsum p
    rw [h0.1,h1.1,zero_add] at h
    exact zero_ne_one h
  have hsplit (p : K×K) : p∉fiber u∪fiber w ↔ p∈P₀ ∨ p∈P₁ := by
    constructor
    · intro h
      have hu : p∉fiber u := fun hp=>h (Or.inl hp)
      have hw : p∉fiber w := fun hp=>h (Or.inr hp)
      rcases binary_scalar_cases (lam (carrier u p)) with h0 | h1
      · exact Or.inl ⟨h0,hu⟩
      · have hh := hsum p
        rw [h1] at hh
        have hz : lam (carrier w p)=0 := add_left_cancel (hh.trans (add_zero _).symm)
        exact Or.inr ⟨hz,hw⟩
    · rintro (h0|h1) (hu|hw)
      · exact h0.2 hu
      · have h := hsum p
        change carrier w p=0 at hw
        rw [h0.1,hw,map_zero,zero_add] at h
        exact zero_ne_one h
      · have h := hsum p
        change carrier u p=0 at hu
        rw [h1.1,hu,map_zero,zero_add] at h
        exact zero_ne_one h
      · exact h1.2 hw
  refine ⟨C₀∪C₁,hC₀.union hC₁,?_,?_,?_⟩
  · rintro F (hF|hF)
    · exact hA₀ F hF
    · exact hA₁ F hF
  · intro p
    change p∉fiber u∪fiber w ↔ _
    rw [hsplit p]
    constructor
    · rintro (h0|h1)
      · obtain ⟨F,hF,hp⟩ := (hcov₀ p).mp h0
        exact ⟨F,Or.inl hF,hp⟩
      · obtain ⟨F,hF,hp⟩ := (hcov₁ p).mp h1
        exact ⟨F,Or.inr hF,hp⟩
    · rintro ⟨F,(hF|hF),hp⟩
      · exact Or.inl ((hcov₀ p).mpr ⟨F,hF,hp⟩)
      · exact Or.inr ((hcov₁ p).mpr ⟨F,hF,hp⟩)
  · rintro F (hF|hF)
    · obtain ⟨p,hp,hpi,hprivate⟩ := hpriv₀ F hF
      refine ⟨p,hp,hpi,?_⟩
      rintro B (hB|hB) hneB
      · exact hprivate B hB hneB
      · intro hpB
        exact hdis p ((hcov₀ p).mpr ⟨F,hF,hpi⟩) ((hcov₁ p).mpr ⟨B,hB,hpB⟩)
    · obtain ⟨p,hp,hpi,hprivate⟩ := hpriv₁ F hF
      refine ⟨p,hp,hpi,?_⟩
      rintro B (hB|hB) hneB
      · intro hpB
        exact hdis p ((hcov₀ p).mpr ⟨B,hB,hpB⟩) ((hcov₁ p).mpr ⟨F,hF,hpi⟩)
      · exact hprivate B hB hneB

end DoubleCritical.PrivateCover
