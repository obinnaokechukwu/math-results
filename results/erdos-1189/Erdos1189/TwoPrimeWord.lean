module
public import Erdos1189.TwoPrimeLabels
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def twoPrime_word_map (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (w : Word (binaryPrimeAlphabet p)) : Word (digitAlphabet (heightModulus p true a)) :=
  fun i => Fin.cast (twoPrime_digit_alphabet p a hp hp3 i) (w (twoPrime_digit_map p a i))

theorem twoPrime_word_onto (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    Function.Surjective (twoPrime_word_map p a hp hp3) := by
  classical
  intro w
  let v : Word (binaryPrimeAlphabet p) := fun j =>
    if h:∃ i, twoPrime_digit_map p a i=j then
      Fin.cast ((twoPrime_digit_alphabet p a hp hp3 (Classical.choose h)).symm.trans
        (congrArg (binaryPrimeAlphabet p) (Classical.choose_spec h))) (w (Classical.choose h))
    else zeroWord _ (by intro i; cases i <;> simp [binaryPrimeAlphabet]; omega) j
  refine ⟨v,?_⟩
  funext i
  apply Fin.ext
  change (v (twoPrime_digit_map p a i)).val=(w i).val
  have hi : ∃ j, twoPrime_digit_map p a j=twoPrime_digit_map p a i := ⟨i,rfl⟩
  simp only [v,dite_eq_left hi]
  have he := twoPrime_digit_injective p a hp hp3 (Classical.choose_spec hi)
  simp only [Fin.val_cast]
  exact congrArg (fun j : Digit (heightModulus p true a)=>(w j).val) he

private theorem twoPrime_digit_exists (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (j : BinaryPrimeDigit) (hj : j∈binaryPrimeSupport true a) :
    ∃ i : Digit (heightModulus p true a), twoPrime_digit_map p a i=j := by
  cases j with
  | none =>
    have hF : (heightModulus p true a).factorization p=1 := by
      simp [heightModulus_factorization _ _ _ hp,show p≠2 by omega]
    have hmem : (p,1)∈digitLocations (heightModulus p true a) := by
      apply (mem_digitLocations _ _ _).mpr
      refine ⟨?_,by omega,by omega⟩
      rw [←Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    let i : Digit (heightModulus p true a) := ⟨(p,1),hmem⟩
    refine ⟨i,?_⟩
    change (if p=2 then some (1-1) else none)=none
    simp [show p≠2 by omega]
  | some j =>
    have hjlt := (some_mem_binaryPrimeSupport true a j).mp hj
    have hF : (heightModulus p true a).factorization 2=a := by
      simp [heightModulus_factorization _ _ _ hp,show (2:ℕ)≠p by omega]
    have hmem : (2,j+1)∈digitLocations (heightModulus p true a) := by
      apply (mem_digitLocations _ _ _).mpr
      refine ⟨?_,by omega,by omega⟩
      rw [←Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    let i : Digit (heightModulus p true a) := ⟨(2,j+1),hmem⟩
    refine ⟨i,?_⟩
    change (if (2:ℕ)=2 then some (j+1-1) else none)=some j
    simp

theorem twoPrime_support_exact (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (b : Bool) (h : ℕ) (hh : h≤a) :
    (modulusSupport (heightModulus p true a) (heightModulus p b h)).image
      (twoPrime_digit_map p a)=binaryPrimeSupport b h := by
  classical
  have hN : heightModulus p b h≠0 := heightModulus_ne_zero p h b hp.pos
  have hAgree (i : Digit (heightModulus p true a)) :
      i∈modulusSupport _ (heightModulus p b h) ↔ twoPrime_digit_map p a i∈binaryPrimeSupport b h := by
    rw [mem_modulusSupport, (digit_prime _ i).pow_dvd_iff_le_factorization hN,
      heightModulus_factorization _ _ _ hp]
    have hpos := digitLevel_pos _ i
    rcases twoPrime_digit_type p a hp hp3 i with ⟨h2,_⟩ | ⟨hq,hlev⟩
    · simp [h2,twoPrime_digit_map,show (2:ℕ)≠p by omega]
      omega
    · simp [hq,hlev,twoPrime_digit_map,show p≠2 by omega]
      by_cases hb : b=true <;> simp [hb]
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hj
    exact he ▸ (hAgree i).mp hi
  · intro hj
    have hjA : j∈binaryPrimeSupport true a := by
      cases j with
      | none => simp
      | some j =>
        exact (some_mem_binaryPrimeSupport true a j).mpr
          (lt_of_lt_of_le ((some_mem_binaryPrimeSupport b h j).mp hj) hh)
    obtain ⟨i,he⟩ := twoPrime_digit_exists p a hp hp3 j hjA
    exact Finset.mem_image.mpr ⟨i,(hAgree i).mpr (he.symm ▸ hj),he⟩

end Erdos1189
