module
public import Erdos1189.ClassificationFamily
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Set.Finite.Lattice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def nontrivialDivisors (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n=>n∣N

/-- The full set of nontrivial divisors of 2^(p−1)p is exactly the
classification family with every smaller mixed height included. -/
theorem sun_divisor_family (p : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    Irreducible (nontrivialDivisors (heightModulus p true (p-1))) := by
  classical
  let a := p-1
  let N := heightModulus p true a
  have hN : 0<N := Nat.pos_of_ne_zero (heightModulus_ne_zero p a true hp.pos)
  have he : nontrivialDivisors N=equalityModuli p a (Finset.range a) := by
    ext n
    constructor
    · intro hn
      have hpure : Finset.Icc 1 a \ omittedHeights p (Finset.range a)=Finset.Icc 1 a := by
        rw [omittedHeights_empty p _ (by simp [a]),Finset.sdiff_empty]
      obtain ⟨⟨hn2,_⟩,hd⟩ : (2≤n ∧ n≤N) ∧ n∣N := by
        simpa [nontrivialDivisors] using hn
      obtain ⟨b,h,hle,hpos,he⟩:=heightModulus_dvd_exhaustive p a n hp hp3 hn2 hd
      change n∈classifiedModuli p a (Finset.Icc 1 a \ omittedHeights p (Finset.range a)) (Finset.range a)
      rw [hpure]
      cases b with
      | false =>
        exact Finset.mem_image.mpr ⟨some (false,h),(pure_mem_markedRows _ _ h).mpr
          (Finset.mem_Icc.mpr ⟨hpos rfl,hle⟩),he.symm⟩
      | true =>
        by_cases hh : h=a
        · subst h
          exact Finset.mem_image.mpr ⟨none,mark_mem_markedRows _ _,he.symm⟩
        · exact Finset.mem_image.mpr ⟨some (true,h),(mixed_mem_markedRows _ _ h).mpr
          (Finset.mem_range.mpr (by omega)),he.symm⟩
    · intro hn
      have hv := classified_valid p a hp _ _ Finset.sdiff_subset n hn
      have hd := classified_dvd p a _ _ Finset.sdiff_subset Finset.Subset.rfl n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv,Nat.le_of_dvd hN hd⟩,hd⟩
  rw [show heightModulus p true (p-1)=N by rfl,he]
  exact equalityModuli_irreducible p a hp hp3 (Finset.range a) Finset.Subset.rfl (by simp [a])

/-- The divisor question is answered by an unbounded family of actual
integers, not merely by an unbounded sequence of overlapping row lists. -/
theorem infinite_irreducible_divisor_sets (x : ℕ) :
    ∃ N : ℕ, x≤N ∧ Irreducible (nontrivialDivisors N) := by
  obtain ⟨p,hpge,hp⟩ := Nat.exists_infinite_primes (max 3 x)
  have hp3 : 3≤p := (Nat.le_max_left _ _).trans hpge
  have hpX : x≤p := (Nat.le_max_right _ _).trans hpge
  refine ⟨heightModulus p true (p-1),hpX.trans ?_,sun_divisor_family p hp hp3⟩
  change p≤2^(p-1)*p
  exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

theorem infinite_irreducible_divisor_family :
    Set.Infinite {N : ℕ | Irreducible (nontrivialDivisors N)} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro x
  obtain ⟨N,hN,hI⟩:=infinite_irreducible_divisor_sets (x+1)
  exact ⟨N,hI,by omega⟩

end Erdos1189
