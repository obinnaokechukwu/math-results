module
public import Erdos1189.TwoPrimeWord
public import Erdos1189.MarkedClassification
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def classifiedModuli (p a : ℕ) (P B : Finset ℕ) : Finset ℕ :=
  (markedRows P B).image (markedModulus p a)

theorem heightModulus_dvd (p a h : ℕ) (b : Bool) (hh : h≤a) :
    heightModulus p b h ∣ heightModulus p true a := by
  cases b <;> simp only [heightModulus, Bool.false_eq_true, ite_false, ite_true,mul_one]
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hh) _
  · exact mul_dvd_mul (pow_dvd_pow _ hh) dvd_rfl

theorem classified_valid (p a : ℕ) (hp : p.Prime) (P B : Finset ℕ)
    (hP : P⊆Finset.Icc 1 a) : ValidModuli (classifiedModuli p a P B) := by
  intro n hn
  obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hn
  rw [←he]
  cases r with
  | none =>
    change 2≤2^a*p
    have hpos : 0<(2:ℕ)^a := pow_pos (by decide) _
    exact hp.two_le.trans (Nat.le_mul_of_pos_left _ hpos)
  | some r =>
    rcases r with ⟨b,h⟩
    cases b with
    | true =>
      change 2≤2^h*p
      exact hp.two_le.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    | false =>
      have h1 := (Finset.mem_Icc.mp (hP ((pure_mem_markedRows P B h).mp hr))).1
      change 2≤2^h*1
      simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h1 : 2^1≤2^h)

theorem classified_dvd (p a : ℕ) (P B : Finset ℕ)
    (hP : P⊆Finset.Icc 1 a) (hB : B⊆Finset.range a) :
    ∀ n∈classifiedModuli p a P B,n∣heightModulus p true a := by
  intro n hn
  obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hn
  rw [←he]
  cases r with
  | none => exact dvd_rfl
  | some r =>
    rcases r with ⟨b,h⟩
    apply heightModulus_dvd
    cases b with
    | false => exact (Finset.mem_Icc.mp (hP ((pure_mem_markedRows P B h).mp hr))).2
    | true => exact Nat.le_of_lt (Finset.mem_range.mp (hB ((mixed_mem_markedRows P B h).mp hr)))

theorem classified_card (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (P B : Finset ℕ) (hB : B⊆Finset.range a) :
    (classifiedModuli p a P B).card=1+P.card+B.card := by
  rw [classifiedModuli,Finset.card_image_of_injOn (markedModulus_injOn p a hp hp3 P B hB),markedRows_card]

theorem classified_digit_bridge (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (P B : Finset ℕ) (hP : P⊆Finset.Icc 1 a) (hB : B⊆Finset.range a) :
    Irreducible (classifiedModuli p a P B) ↔
    RowIrreducible (binaryPrimeAlphabet p) (markedSupport true a) (markedRows P B) := by
  classical
  let N := heightModulus p true a
  let S := classifiedModuli p a P B
  have hv : ValidModuli S := classified_valid p a hp P B hP
  have hd : ∀ n∈S,n∣N := classified_dvd p a P B hP hB
  have hN : 0<N := Nat.pos_of_ne_zero (heightModulus_ne_zero p a true hp.pos)
  have h := (primeDigitEncoding S N hv hN hd).irreducible_iff hv Finset.Subset.rfl
  refine h.trans ?_
  symm
  apply rowIrreducible_relabel (binaryPrimeAlphabet p) (digitAlphabet N) (markedSupport true a)
    (modulusSupport N) (markedRows P B) (markedModulus p a) (twoPrime_word_map p a hp hp3)
    (twoPrime_word_onto p a hp hp3) (markedModulus_injOn p a hp hp3 P B hB) _ (binaryPrimeAlphabet_ge p (by omega))
  intro r hr u v
  have he : (modulusSupport N (markedModulus p a r)).image (twoPrime_digit_map p a) = markedSupport true a r := by
    cases r with
    | none => exact twoPrime_support_exact p a hp hp3 true a (Nat.le_refl _)
    | some r =>
      rcases r with ⟨b,j⟩
      have hj : j≤a := by
        cases b with
        | false => exact (Finset.mem_Icc.mp (hP ((pure_mem_markedRows P B j).mp hr))).2
        | true => exact Nat.le_of_lt (Finset.mem_range.mp (hB ((mixed_mem_markedRows P B j).mp hr)))
      exact twoPrime_support_exact p a hp hp3 b j hj
  constructor
  · intro h i hi
    apply Fin.ext
    change (u (twoPrime_digit_map p a i)).val=(v (twoPrime_digit_map p a i)).val
    have hmem : twoPrime_digit_map p a i∈markedSupport true a r := by
      rw [←he]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact congrArg Fin.val (h _ hmem)
  · intro h j hj
    rw [←he] at hj
    obtain ⟨i,hi,heq⟩:=Finset.mem_image.mp hj
    subst j
    apply Fin.ext
    exact congrArg (fun z : Fin (digitAlphabet N i)=>z.val) (h i hi)

theorem classified_irreducible_iff (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (P B : Finset ℕ) (hP : P⊆Finset.Icc 1 a) (hB : B⊆Finset.range a)
    (hc : 1+P.card+B.card=a+p) :
    Irreducible (classifiedModuli p a P B) ↔
      p-1≤B.card ∧ P=Finset.Icc 1 a \ omittedHeights p B := by
  rw [classified_digit_bridge p a hp hp3 P B hP hB]
  exact marked_classification p hp3 a P B hP (fun j hj=>Finset.mem_Icc.mpr
    ⟨Nat.zero_le _,Nat.le_of_lt (Finset.mem_range.mp (hB hj))⟩) hc

end Erdos1189
