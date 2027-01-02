module
public import Erdos1189.TightDigitOrder
public import Erdos1189.PrimeDigitCost
public import Erdos1189.ReciprocalWeight
public import Mathlib.NumberTheory.Harmonic.Bounds
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The literal p−1 auxiliary moduli ending at the digit p^j. -/
def tightAuxRows (N : ℕ) (i : Digit N) : Finset ℕ :=
  (Finset.Icc 1 (digitAlphabet N i-1)).image (fun d=>digitAlphabet N i^digitLevel N i*d)

theorem tightAuxRows_card (N : ℕ) (i : Digit N) : (tightAuxRows N i).card=digitAlphabet N i-1 := by
  unfold tightAuxRows
  rw [Finset.card_image_of_injective _ (fun _ _ h=>Nat.mul_left_cancel (pow_pos (digit_prime N i).pos _) h)]
  rw [Nat.card_Icc]
  omega

theorem tightAuxRows_support_self (N : ℕ) (i : Digit N) {n : ℕ} (hn : n∈tightAuxRows N i) :
    i∈modulusSupport N n := by
  obtain ⟨d,_,rfl⟩:=Finset.mem_image.mp hn
  exact (mem_modulusSupport N _ i).mpr (dvd_mul_right _ _)

theorem tightAuxRows_valid (N : ℕ) (i : Digit N) {n : ℕ} (hn : n∈tightAuxRows N i) : 2≤n := by
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
  have hD := (Finset.mem_Icc.mp hd).1
  have hpw : digitAlphabet N i≤digitAlphabet N i^digitLevel N i := Nat.le_self_pow (Nat.ne_of_gt (digitLevel_pos N i)) _
  exact (digitAlphabet_ge_two N i).trans (hpw.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (digitAlphabet N i^digitLevel N i) hD))

theorem tightAuxRows_dvd (N : ℕ) (hN : N≠0) (i : Digit N)
    (hSmall : ∀ d,1≤d→d<digitAlphabet N i→d∣N) {n : ℕ} (hn : n∈tightAuxRows N i) : n∣N := by
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hd1,hd2⟩:=Finset.mem_Icc.mp hd
  have hp := digit_prime N i
  have hlt : d<digitAlphabet N i := by omega
  have hpc : Nat.Coprime (digitAlphabet N i) d := hp.coprime_iff_not_dvd.mpr
    (fun h=> (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hd1 h))
  have hpow : digitAlphabet N i^digitLevel N i∣N :=
    (hp.pow_dvd_iff_le_factorization hN).mpr (digitLevel_le N i)
  exact (hpc.pow_left _).mul_dvd_of_dvd_of_dvd hpow (hSmall d hd1 hlt)

/-- The support of an auxiliary modulus has no digit later than its ending
prime-power digit. This is the physical adjacency needed by Extension. -/
theorem tightAuxRows_support_earlier (N : ℕ) (i z : Digit N) {n : ℕ}
    (hn : n∈tightAuxRows N i) (hz : z∈modulusSupport N n) :
    digitAlphabet N z<digitAlphabet N i ∨
      digitAlphabet N z=digitAlphabet N i ∧ digitLevel N z≤digitLevel N i := by
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hd1,hd2⟩:=Finset.mem_Icc.mp hd
  let p:=digitAlphabet N i
  let q:=digitAlphabet N z
  let j:=digitLevel N i
  let l:=digitLevel N z
  have hp:p.Prime:=digit_prime N i
  have hq:q.Prime:=digit_prime N z
  have hlt : d<p := by change d≤p-1 at hd2;omega
  have hNd : d≠0:=by omega
  have hPN : p^j≠0:=pow_ne_zero _ hp.ne_zero
  have hDiv : q^l∣p^j*d := (mem_modulusSupport N _ z).mp hz
  have hf := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hPN hNd)).mp hDiv
  rw [Nat.factorization_mul hPN hNd,add_apply] at hf
  by_cases hqp : q=p
  · right
    refine ⟨hqp,?_⟩
    have hpd : ¬p∣d := fun h=>(Nat.not_le_of_lt hlt) (Nat.le_of_dvd hd1 h)
    rw [hqp,Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hpd,Nat.add_zero] at hf
    exact hf
  · left
    have h0 : (p^j).factorization q=0 := by
      rw [hp.factorization_pow,Finsupp.single_eq_of_ne hqp]
    rw [h0,Nat.zero_add] at hf
    have hD : q^l∣d := (hq.pow_dvd_iff_le_factorization hNd).mpr hf
    have hqp' : q∣q^l := by
      have hl : 1≤l:=digitLevel_pos N z
      simpa only [pow_one] using (show q^1∣q^l from pow_dvd_pow q hl)
    exact (Nat.le_of_dvd hd1 (hqp'.trans hD)).trans_lt hlt

theorem tightAuxRows_weight (N : ℕ) (i : Digit N) :
    reciprocalWeight (tightAuxRows N i)=
      ((digitAlphabet N i^digitLevel N i:ℕ):ℚ)⁻¹*harmonic (digitAlphabet N i-1) := by
  unfold reciprocalWeight tightAuxRows
  rw [Finset.sum_image (fun _ _ _ _ h=>Nat.mul_left_cancel (pow_pos (digit_prime N i).pos _) h),harmonic_eq_sum_Icc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.cast_mul,mul_inv_rev,mul_comm]

end Erdos1189
