module
public import Erdos1189.MarkedBinaryModel
public import Erdos1189.PrimeDigitModel
public import Erdos1189.RowRelabel
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def heightModulus (p : ℕ) (b : Bool) (h : ℕ) : ℕ := 2^h * (if b then p else 1)

def markedModulus (p a : ℕ) : MarkedRow→ℕ
  | none => heightModulus p true a
  | some (b,h) => heightModulus p b h

theorem heightModulus_ne_zero (p h : ℕ) (b : Bool) (hp : 0<p) :
    heightModulus p b h≠0 := by
  unfold heightModulus
  cases b <;> simp [Nat.ne_of_gt hp]

theorem heightModulus_factorization (p h : ℕ) (b : Bool) (hp : p.Prime) (q : ℕ) :
    (heightModulus p b h).factorization q =
      (if q=2 then h else 0)+(if b=true ∧ q=p then 1 else 0) := by
  cases b with
  | false =>
    simp [heightModulus,(by decide : Nat.Prime 2).factorization_pow,Finsupp.single_apply,eq_comm]
  | true =>
    simp [heightModulus,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hp.ne_zero,
      (by decide : Nat.Prime 2).factorization_pow,hp.factorization,
      Finsupp.single_apply,eq_comm]

theorem heightModulus_injective (p : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    {b c : Bool} {h j : ℕ} (he : heightModulus p b h=heightModulus p c j) :
    b=c ∧ h=j := by
  have hne : p≠2 := by omega
  have h2 := congrArg (fun n : ℕ=>n.factorization 2) he
  have hq := congrArg (fun n : ℕ=>n.factorization p) he
  simp only [heightModulus_factorization _ _ _ hp,show (2:ℕ)≠p by omega,
    hne,and_false,ite_false,add_zero,zero_add,and_true] at h2 hq
  exact ⟨by cases b <;> cases c <;> simp_all,h2⟩

theorem markedModulus_injOn (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (P B : Finset ℕ) (hB : B⊆Finset.range a) :
    Set.InjOn (markedModulus p a) ↑(markedRows P B) := by
  intro r hr s hs he
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some q =>
      rcases q with ⟨b,h⟩
      obtain ⟨hb,hh⟩ := heightModulus_injective p hp hp3 he
      subst b; subst h
      have hma := (mixed_mem_markedRows P B a).mp hs
      have hlt := Finset.mem_range.mp (hB hma)
      omega
  | some q =>
    rcases q with ⟨b,h⟩
    cases s with
    | none =>
      obtain ⟨hb,hh⟩ := heightModulus_injective p hp hp3 he
      subst b; subst h
      have hma := (mixed_mem_markedRows P B a).mp hr
      have hlt := Finset.mem_range.mp (hB hma)
      omega
    | some q =>
      rcases q with ⟨c,j⟩
      obtain ⟨hb,hh⟩ := heightModulus_injective p hp hp3 he
      simp [hb,hh]

/-- Actual digit identification: only the prime p or a binary coordinate,
and the unique p-digit has level one. -/
theorem twoPrime_digit_type (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (i : Digit (heightModulus p true a)) :
    (digitAlphabet _ i=2 ∧ digitLevel _ i≤a) ∨
      (digitAlphabet _ i=p ∧ digitLevel _ i=1) := by
  have hpos := digitLevel_pos _ i
  have hle := digitLevel_le _ i
  rw [heightModulus_factorization _ _ _ hp] at hle
  by_cases h2 : digitAlphabet (heightModulus p true a) i=2
  · left
    refine ⟨h2,?_⟩
    simp [h2,show (2:ℕ)≠p by omega] at hle
    exact hle
  · right
    by_cases hq : digitAlphabet (heightModulus p true a) i=p
    · refine ⟨hq,?_⟩
      simp [hq,show p≠2 by omega] at hle
      omega
    · simp [h2,hq] at hle
      omega

def twoPrime_digit_map (p a : ℕ) (i : Digit (heightModulus p true a)) : BinaryPrimeDigit :=
  if digitAlphabet _ i=2 then some (digitLevel _ i-1) else none

theorem twoPrime_digit_alphabet (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (i : Digit (heightModulus p true a)) :
    binaryPrimeAlphabet p (twoPrime_digit_map p a i)=digitAlphabet _ i := by
  rcases twoPrime_digit_type p a hp hp3 i with ⟨h,_⟩ | ⟨h,_⟩
  · simp [twoPrime_digit_map,h,binaryPrimeAlphabet]
  · simp [twoPrime_digit_map,h,binaryPrimeAlphabet,show p≠2 by omega]

theorem twoPrime_digit_injective (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    Function.Injective (twoPrime_digit_map p a) := by
  intro i j he
  rcases twoPrime_digit_type p a hp hp3 i with ⟨h2i,hLi⟩ | ⟨hpi,hLi⟩ <;>
    rcases twoPrime_digit_type p a hp hp3 j with ⟨h2j,hLj⟩ | ⟨hpj,hLj⟩
  · have hlev : digitLevel _ i-1=digitLevel _ j-1 := by
      simpa [twoPrime_digit_map,h2i,h2j] using he
    have hi := digitLevel_pos _ i
    have hj := digitLevel_pos _ j
    apply Subtype.ext
    apply Prod.ext
    · exact h2i.trans h2j.symm
    · change digitLevel _ i=digitLevel _ j
      omega
  · simp [twoPrime_digit_map,h2i,hpj,show p≠2 by omega] at he
  · simp [twoPrime_digit_map,hpi,h2j,show p≠2 by omega] at he
  · apply Subtype.ext
    exact Prod.ext (hpi.trans hpj.symm) (hLi.trans hLj.symm)

end Erdos1189
