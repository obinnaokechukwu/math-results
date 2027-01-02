module
public import Erdos1189.PhysicalMultiplierChoice
public import Erdos1189.AuxiliaryEscape
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The actual support of a physical auxiliary modulus p^j d has
its ending digit (p,j); every other digit is at a preceding prime
or at a weakly earlier level of the same prime. -/
theorem auxiliary_modulus_support_order (N p j d:ℕ)
    (hp:p.Prime) (hj:0<j) (hd:0<d)
    (hD:∀ q∈d.primeFactors,q<p)
    (i:Digit N) (hi:i∈modulusSupport N (p^j*d)) :
    digitAlphabet N i<p ∨
      (digitAlphabet N i=p ∧ digitLevel N i≤j) := by
  let q:=digitAlphabet N i
  let k:=digitLevel N i
  have hq:q.Prime:=digit_prime N i
  have hk:0<k:=digitLevel_pos N i
  have hdiv:q^k∣p^j*d:=(mem_modulusSupport N _ i).mp hi
  have hm:0<p^j*d:=Nat.mul_pos (pow_pos hp.pos _) hd
  have hqdiv:q∣p^j*d:=(dvd_pow_self q hk.ne').trans hdiv
  have hqmem:q∈(p^j*d).primeFactors:=hq.mem_primeFactors hqdiv hm.ne'
  rw [auxiliary_modulus_primeFactors p j d hp hj hd] at hqmem
  rcases Finset.mem_insert.mp hqmem with he|he
  · right
    refine ⟨he,?_⟩
    have ht:= (hq.pow_dvd_iff_le_factorization hm.ne').mp hdiv
    rw [he,auxiliary_modulus_level p j d hp hd hD] at ht
    exact ht
  · exact Or.inl (hD q he)

/-- No prime outside the original auxiliary prime set can appear in
an ending-row support. This follows from literal prime factorization. -/
theorem auxiliary_modulus_support_prime (N p j d:ℕ)
    (hp:p.Prime) (hj:0<j) (hd:0<d)
    (S:Finset ℕ) (hpS:p∈S) (hD:d.primeFactors⊆S)
    (i:Digit N) (hi:i∈modulusSupport N (p^j*d)) :
    digitAlphabet N i∈S := by
  let q:=digitAlphabet N i
  let k:=digitLevel N i
  have hk:0<k:=digitLevel_pos N i
  have hdiv:q^k∣p^j*d:=(mem_modulusSupport N _ i).mp hi
  have hdvd:q∣p^j*d:=(dvd_pow_self q hk.ne').trans hdiv
  have hqmem:q∈(p^j*d).primeFactors:=
    (digit_prime N i).mem_primeFactors hdvd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hd.ne')
  rw [auxiliary_modulus_primeFactors p j d hp hj hd] at hqmem
  rcases Finset.mem_insert.mp hqmem with he|he
  · change q∈S
    rw [he]
    exact hpS
  · exact hD he

/-- Literal physical row labels of one ending digit, one modulus
for each selected positive multiplier. -/
def physicalEndingRows (N:ℕ) (i:Digit N) (M:Finset ℕ) : Finset ℕ :=
  M.image (fun d=>digitAlphabet N i ^ digitLevel N i*d)

theorem physicalEndingRows_card (N:ℕ) (i:Digit N) (M:Finset ℕ) :
    (physicalEndingRows N i M).card=M.card := by
  unfold physicalEndingRows
  apply Finset.card_image_of_injOn
  intro d _ e _ h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (digit_prime N i).pos _) h

theorem physicalEndingRows_last (N:ℕ) (i:Digit N) (M:Finset ℕ)
    (n:ℕ) (hn:n∈physicalEndingRows N i M) : i∈modulusSupport N n := by
  obtain ⟨d,_,rfl⟩:=Finset.mem_image.mp hn
  exact (mem_modulusSupport N _ i).mpr (dvd_mul_right _ _)

/-- Arithmetic instantiation of the general auxiliary extension
construction. The premises describe actual ordered digits and actual
multiplier lists only, and the support/ending/row-count laws of the
abstract schedule are proved from the original integer moduli. -/
def physicalAuxiliarySchedule (N m:ℕ) (S:Finset ℕ)
    (e:Fin m ↪ Digit N) (M:Fin m→Finset ℕ)
    (hS:∀ j,digitAlphabet N (e j)∈S)
    (hAll:∀ i:Digit N,digitAlphabet N i∈S→∃ j,e j=i)
    (hOrder:∀ k j:Fin m,
      (digitAlphabet N (e k)<digitAlphabet N (e j) ∨
       (digitAlphabet N (e k)=digitAlphabet N (e j) ∧
        digitLevel N (e k)≤digitLevel N (e j))) → k.val≤j.val)
    (hCard:∀ j,(M j).card=digitAlphabet N (e j)-1)
    (hMult:∀ j d,d∈M j→0<d ∧ d.primeFactors⊆S ∧
       ∀ q∈d.primeFactors,q<digitAlphabet N (e j)) :
    AuxiliarySchedule (digitAlphabet N) (modulusSupport N) m where
  digit:=e
  injective:=e.injective
  rows j:=physicalEndingRows N (e j) (M j)
  card_rows j:=(physicalEndingRows_card N (e j) (M j)).trans (hCard j)
  last_mem j n hn:=physicalEndingRows_last N (e j) (M j) n hn
  earlier j n hn i hi:=by
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
    have h:=hMult j d hd
    have hprime:=auxiliary_modulus_support_prime N
      (digitAlphabet N (e j)) (digitLevel N (e j)) d
      (digit_prime N (e j)) (digitLevel_pos N (e j)) h.1 S (hS j) h.2.1 i hi
    obtain ⟨k,hk⟩:=hAll i hprime
    have hbefore:=auxiliary_modulus_support_order N
      (digitAlphabet N (e j)) (digitLevel N (e j)) d
      (digit_prime N (e j)) (digitLevel_pos N (e j)) h.1 h.2.2 i hi
    rw [←hk] at hbefore
    exact ⟨k,hOrder k j hbefore,hk⟩

end Erdos1189
