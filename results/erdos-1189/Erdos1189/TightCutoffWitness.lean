module
public import Erdos1189.TightWitness
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The actual lcm(1,...,X); omitting 1 changes no divisibility condition. -/
def cutoffPeriod (X : ℕ) : ℕ := commonPeriod (Finset.Icc 2 X)

theorem cutoffPeriod_pos (X : ℕ) : 0<cutoffPeriod X :=
  period_pos (fun _ hn=>(Finset.mem_Icc.mp hn).1)

theorem dvd_cutoffPeriod {X d : ℕ} (hd : 0<d) (hX : d≤X) : d∣cutoffPeriod X := by
  by_cases he:d=1
  · simp [he]
  · exact modulus_dvd_period (Finset.mem_Icc.mpr ⟨by omega,hX⟩)

theorem prime_dvd_cutoffPeriod_le {X p : ℕ} (hp : p.Prime) (hD : p∣cutoffPeriod X) : p≤X := by
  change p∣commonPeriod (Finset.Icc 2 X) at hD
  obtain ⟨n,hn,hpn⟩:=primePow_dvd_period_find (Finset.Icc 2 X) (fun _ hn=>(Finset.mem_Icc.mp hn).1)
    hp (by decide:0<1) (by simpa only [pow_one] using hD)
  exact (Nat.le_of_dvd (by have h:2≤n:=(Finset.mem_Icc.mp hn).1;omega) (by simpa only [pow_one] using hpn)).trans (Finset.mem_Icc.mp hn).2

/-- Extra binary digits distinguish the terminal lcm from every ordinary
auxiliary row. Smaller multipliers really divide the cutoff lcm. -/
theorem tight_cutoff_witness (X e : ℕ) (hX : 3≤X) (he : X≤2^e) :
    let N:=cutoffPeriod X*2^e
    ∃ S : Finset ℕ, Irreducible S ∧ commonPeriod S=N ∧
      S.card=primePowerCost (cutoffPeriod X)+e+1 ∧
      reciprocalWeight S=(N:ℚ)⁻¹+∑ i:Digit N,
        ((digitAlphabet N i^digitLevel N i:ℕ):ℚ)⁻¹*harmonic (digitAlphabet N i-1) := by
  dsimp only
  let N:=cutoffPeriod X*2^e
  have hL:=cutoffPeriod_pos X
  have hN:0<N:=Nat.mul_pos hL (pow_pos (by decide) _)
  have hLdvd:cutoffPeriod X∣N:=dvd_mul_right _ _
  have h2:2∣N:=(dvd_cutoffPeriod (by decide) (by omega)).trans hLdvd
  have h3:3∣N:=(dvd_cutoffPeriod (by decide) hX).trans hLdvd
  have h2pow:2^e∣N:=dvd_mul_left _ _
  have hPrime : ∀ i:Digit N,digitAlphabet N i≤X:=by
    intro i
    let p:=digitAlphabet N i
    have hp:p.Prime:=digit_prime N i
    have hpd:p^digitLevel N i∣N:=(hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN)).mpr (digitLevel_le N i)
    have hd:p∣N:= (show p∣p^digitLevel N i from by
      simpa only [pow_one] using pow_dvd_pow p (show 1≤digitLevel N i from digitLevel_pos N i)).trans hpd
    rcases (hp.dvd_mul.mp hd) with h | h
    · exact prime_dvd_cutoffPeriod_le hp h
    · have hp2 : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      change p≤X
      rw [hp2]
      omega
  have hSmall : ∀ i:Digit N,∀ d,1≤d→d<digitAlphabet N i→d∣N:=by
    intro i d hd hl
    exact (dvd_cutoffPeriod hd (hl.le.trans (hPrime i))).trans hLdvd
  have hTop : ∀ i:Digit N,N∉tightAuxRows N i:=by
    intro i hi
    obtain ⟨d,hd,hEq⟩:=Finset.mem_image.mp hi
    obtain ⟨hd1,hd2⟩:=Finset.mem_Icc.mp hd
    let p:=digitAlphabet N i
    let j:=digitLevel N i
    have hp:p.Prime:=digit_prime N i
    have hdlt:d<p:=by change d≤p-1 at hd2;omega
    change p^j*d=N at hEq
    by_cases hp2:p=2
    · have hdOne:d=1:=by omega
      rw [hp2,hdOne,mul_one] at hEq
      have hbad:3∣2:=Nat.prime_three.dvd_of_dvd_pow (hEq.symm ▸ h3)
      exact (by decide : ¬3∣2) hbad
    · have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (fun h=>hp2 h.symm)
      have hcop := (hc.pow_left e).pow_right j
      have hDiv : 2^e∣d := hcop.dvd_of_dvd_mul_left (hEq.symm ▸ h2pow)
      have hdge:=Nat.le_of_dvd hd1 hDiv
      exact (Nat.not_le_of_lt (hdlt.trans_le (hPrime i))) (he.trans hdge)
  obtain ⟨S,hI,hP,hCard,hW⟩:=tight_witness N (Nat.le_of_dvd hN h2) hSmall hTop
  refine ⟨S,hI,hP,?_,hW⟩
  rw [hCard,show primePowerCost N=primePowerCost (cutoffPeriod X)+e from primePowerCost_mul_two_pow (Nat.ne_of_gt hL) e]

end Erdos1189
