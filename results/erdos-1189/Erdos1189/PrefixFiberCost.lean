module
public import Erdos1189.PackedModuliCount

@[expose] public section
open scoped BigOperators
namespace Erdos1189

/-- The actual prime fibers of a digit subset have the literal retained
p−2 cost used in the fractional-height comparison. -/
theorem areaDigitWeight_fiber_cost (N : ℕ) (D : Finset (Digit N)) :
    packWeight (areaDigitWeight N) D =
      ∑ p∈(N.primeFactors.filter fun p=>5≤p),((digitFiber D p).card:ℝ)*((p:ℝ)-2) := by
  classical
  let P:=N.primeFactors
  have hc : P.biUnion (digitFiber D)=D := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,hi⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hi).1
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨digitAlphabet N i,(mem_digitLocations N i.val.1 i.val.2).mp i.property |>.1,
        Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have hd : (↑P : Set ℕ).PairwiseDisjoint (digitFiber D) := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun i hi hj=>?_
    exact hpq ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  unfold packWeight
  have hs : (∑ i∈P.biUnion (digitFiber D),areaDigitWeight N i)=∑ p∈P,∑ i∈digitFiber D p,areaDigitWeight N i :=
    Finset.sum_biUnion hd
  rw [hc] at hs
  rw [hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hlarge : 5≤p
  · rw [ite_eq_left hlarge]
    have hEq : ∀ i∈digitFiber D p,areaDigitWeight N i=(p:ℝ)-2 := by
      intro i hi
      have hpi := (Finset.mem_filter.mp hi).2
      simp [areaDigitWeight,hpi,hlarge]
    rw [Finset.sum_congr rfl hEq]
    simp only [Finset.sum_const,nsmul_eq_mul]
  · rw [ite_eq_right hlarge]
    have hEq : ∀ i∈digitFiber D p,areaDigitWeight N i=0 := by
      intro i hi
      have hpi := (Finset.mem_filter.mp hi).2
      simp [areaDigitWeight,hpi,hlarge]
    rw [Finset.sum_congr rfl hEq]
    simp

/-- Scattered retained digits at p are no more numerous than its genuine
prime-factorization exponent. -/
theorem digitFiber_card_le_factorization (N : ℕ) (D : Finset (Digit N)) (p : ℕ) :
    (digitFiber D p).card≤N.factorization p := by
  classical
  let F:=digitFiber D p
  have hsub : F.image (digitLevel N)⊆Finset.Icc 1 (N.factorization p) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hp := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨digitLevel_pos N i,by simpa only [hp] using digitLevel_le N i⟩
  have hinj : Set.InjOn (digitLevel N) (↑F : Set (Digit N)) := by
    intro i hi j hj he
    have hpi := (Finset.mem_filter.mp hi).2
    have hpj := (Finset.mem_filter.mp hj).2
    exact Subtype.ext (Prod.ext (hpi.trans hpj.symm) he)
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Nat.card_Icc] at h
  simpa using h

end Erdos1189
