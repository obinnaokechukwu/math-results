module
public import Erdos1189.PrimeDigitCost
public import Erdos1189.ReciprocalDigitBill
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Read the reverse matching back on the actual moduli and actual prime-power
coordinates of their least common multiple. The omitted row is arbitrary. -/
theorem actual_matched_moduli (S : Finset ℕ) (hS : Irreducible S) (r : ℕ) :
    ∃ T : Finset ℕ, T⊆S.erase r ∧ T.card=primePowerCost (commonPeriod S) ∧
      reciprocalWeight T≤∑ i : Digit (commonPeriod S),
        ((digitAlphabet (commonPeriod S) i ^ digitLevel (commonPeriod S) i:ℕ):ℚ)⁻¹ *
          harmonic (digitAlphabet (commonPeriod S) i-1) := by
  classical
  let N:=commonPeriod S
  let p:=digitAlphabet N
  let U:Finset (Digit N):=Finset.univ
  let q:Digit N→ℕ:=fun i=>p i^digitLevel N i
  have hR : RowIrreducible p (modulusSupport N) S :=
    (irreducible_iff_primeDigit S hS.1.1).mp hS
  have hM := match_digitCopies_omit p (digitAlphabet_ge_two N) (modulusSupport N) S hR r
  have hUsed : usedDigits (modulusSupport N) S=U := usedDigits_commonPeriod S hS.1.1
  rw [hUsed] at hM
  obtain ⟨f,hf,hrel⟩:=hM
  let g : digitCopies p U→ℕ:=fun c=>(f c).val
  have hg : Function.Injective g := fun a b he=>hf (Subtype.ext he)
  have hgSub : ∀ c,g c∈S.erase r:=fun c=>(f c).property
  have hq : ∀ i∈U,0<q i:=fun i _=>pow_pos (digit_prime N i).pos _
  have hpos : ∀ c,0<g c := by
    intro c
    have h := hS.1.1 (g c) (Finset.mem_erase.mp (hgSub c)).2
    omega
  have hdiv : ∀ c,q c.val.1∣g c := fun c=>(mem_modulusSupport N (g c) c.val.1).mp (hrel c)
  obtain ⟨hCard,hW⟩:=reciprocal_digit_bill p U q g hg hq hpos hdiv
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · intro n hn
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hn
    exact hgSub c
  · exact hCard.trans (digitCost_univ N)
  · change reciprocalWeight (Finset.univ.image g)≤∑ i : Digit N,(q i:ℚ)⁻¹*harmonic (p i-1)
    change reciprocalWeight (Finset.univ.image g)≤∑ i : ↥(Finset.univ : Finset (Digit N)),
      (q i.val:ℚ)⁻¹*harmonic (p i.val-1) at hW
    rw [Finset.univ_eq_attach (Finset.univ : Finset (Digit N)),
      Finset.sum_attach (Finset.univ : Finset (Digit N)) (fun i : Digit N=>(q i:ℚ)⁻¹*harmonic (p i-1))] at hW
    exact hW

/-- The exact prime-power harmonic charge for the actual period. -/
def digitHarmonicSum (N : ℕ) : ℚ := ∑ i : Digit N,
  ((digitAlphabet N i ^ digitLevel N i:ℕ):ℚ)⁻¹ * harmonic (digitAlphabet N i-1)

theorem actual_tight_erase_bill (S : Finset ℕ) (hS : Irreducible S) (r : ℕ) (hr:r∈S)
    (he : primePowerCost (commonPeriod S)=S.card-1) :
    reciprocalWeight (S.erase r)≤digitHarmonicSum (commonPeriod S) := by
  obtain ⟨T,hT,hCard,hW⟩:=actual_matched_moduli S hS r
  have hEq : T=S.erase r := Finset.eq_of_subset_of_card_le hT (by rw [Finset.card_erase_of_mem hr,hCard,he])
  rw [hEq] at hW
  exact hW

theorem reciprocalWeight_erase_add (S : Finset ℕ) (r:ℕ) (hr:r∈S) :
    reciprocalWeight (S.erase r)+(r:ℚ)⁻¹=reciprocalWeight S := by
  exact Finset.sum_erase_add S (fun n:ℕ=>(n:ℚ)⁻¹) hr

end Erdos1189
