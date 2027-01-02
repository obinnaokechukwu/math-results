module
public import Erdos1189.SlackMatching
public import Erdos1189.PrimeHarmonicAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem actual_digit_sum_eq (N:ℕ) (f:ℕ→ℕ→ℝ) :
    (∑ i:Digit N,f (digitAlphabet N i) (digitLevel N i))=
      ∑ p∈N.primeFactors,∑ j∈Icc 1 (N.factorization p),f p j := by
  classical
  rw [Finset.univ_eq_attach (digitLocations N)]
  change (∑ i∈(digitLocations N).attach,f i.val.1 i.val.2)=_
  rw [Finset.sum_attach (digitLocations N) (fun i:ℕ×ℕ=>f i.1 i.2)]
  have hD:Set.PairwiseDisjoint (↑N.primeFactors:Set ℕ)
      (fun p=>(Icc 1 (N.factorization p)).image (fun j=>(p,j))) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨j,_,hja⟩:=mem_image.mp hqa
    obtain ⟨k,_,hkb⟩:=mem_image.mp hqb
    exact hab ((congrArg Prod.fst hja).trans (congrArg Prod.fst hkb).symm)
  unfold digitLocations
  rw [sum_biUnion hD]
  apply sum_congr rfl
  intro p _
  rw [sum_image (fun a _ b _ h=>congrArg Prod.snd h)]

noncomputable def slackFirstCharge (D Y:ℝ) (p:ℕ) : ℝ :=
  if (p:ℝ)≤Real.sqrt D then ((p:ℝ)-1)/D else if (p:ℝ)≤Y then (p:ℝ)⁻¹ else 0

noncomputable def slackDigitCharge (D Y:ℝ) (p j:ℕ) : ℝ :=
  if j=1 then slackFirstCharge D Y p
  else (((p^j:ℕ):ℝ)⁻¹)*(harmonic (p-1):ℝ)

theorem slack_digit_block_bound {S R:Finset ℕ} (hI:Irreducible S) (M:ActualSlackMatching S)
    (D Y:ℝ) (hD:0<D) (_hd:Real.sqrt D≤Y)
    (hR:∀ n∈R,D≤(n:ℝ))
    (hCut:∀ n∈R,∀ p:ℕ,p.Prime→p∣n→(p:ℝ)≤Y)
    (hSquare:∀ n∈R,∀ p:ℕ,p.Prime→p∣n→Real.sqrt D<(p:ℝ)→(p:ℝ)^2≤n)
    (i:Digit (commonPeriod S)) :
    reciprocalMass (R∩M.block i)≤slackDigitCharge D Y (digitAlphabet (commonPeriod S) i) (digitLevel (commonPeriod S) i) := by
  let N:=commonPeriod S
  let p:=digitAlphabet N i
  let j:=digitLevel N i
  let T:=R∩M.block i
  have hp:=digit_prime N i
  have hp0:0<(p:ℝ):=by exact_mod_cast hp.pos
  have hcard:T.card≤p-1:=by
    rw [←M.block_card i]
    exact card_le_card inter_subset_right
  have hcardR:(T.card:ℝ)≤(p:ℝ)-1:=by
    have h: (T.card:ℝ)≤((p-1:ℕ):ℝ):=by exact_mod_cast hcard
    rwa [Nat.cast_sub hp.one_le,Nat.cast_one] at h
  have hDiv:∀ n∈T,p^j∣n:=fun n hn=>M.block_div i n (mem_inter.mp hn).2
  by_cases hj:j=1
  · change reciprocalMass T≤slackDigitCharge D Y p j
    rw [slackDigitCharge,ite_eq_left hj,slackFirstCharge]
    split_ifs with hlo hhi
    · exact (reciprocalMass_card_div_bound T D hD (fun n hn=>hR n (mem_inter.mp hn).1)).trans
        (div_le_div_of_nonneg_right hcardR hD.le)
    · have hSquareT:∀ n∈T,(p:ℝ)^2≤n:=by
        intro n hn
        have he:=hDiv n hn
        rw [hj,pow_one] at he
        exact hSquare n (mem_inter.mp hn).1 p hp he (lt_of_not_ge hlo)
      refine (reciprocalMass_card_div_bound T ((p:ℝ)^2) (by positivity) hSquareT).trans ?_
      apply (div_le_iff₀ (by positivity:(0:ℝ)<(p:ℝ)^2)).mpr
      have he:(p:ℝ)⁻¹*(p:ℝ)^2=(p:ℝ):=by field_simp
      rw [he]
      linarith
    · have hEmpty:T=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        have he:=hDiv n hn
        rw [hj,pow_one] at he
        exact hhi (hCut n (mem_inter.mp hn).1 p hp he)
      simp [hEmpty,reciprocalMass]
  · change reciprocalMass T≤slackDigitCharge D Y p j
    rw [slackDigitCharge,ite_eq_right hj,reciprocalMass_eq_weight]
    have hW:=reciprocalWeight_multiples T (p^j) (p-1) (pow_pos hp.pos _)
      (fun n hn=>by have h:=hI.1.1 n (M.block_subset i (mem_inter.mp hn).2);omega) hDiv hcard
    have hWR := (Rat.cast_le (K:=ℝ)).mpr hW
    simpa only [Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast] using hWR

theorem slack_per_prime_bound (D Y:ℝ) (p e:ℕ) (hp:2≤p) (he:0<e) :
    (∑ j∈Icc 1 e,slackDigitCharge D Y p j)≤slackFirstCharge D Y p+tightPrimeTail p := by
  classical
  let P:=Icc 1 e
  have hmem:1∈P:=mem_Icc.mpr ⟨le_rfl,he⟩
  have hsplit: (∑ j∈P,slackDigitCharge D Y p j)=slackFirstCharge D Y p+
      ∑ j∈P.erase 1,(((p^j:ℕ):ℝ)⁻¹)*((harmonic (p-1):ℚ):ℝ) := by
    rw [←sum_erase_add P _ hmem,add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [slackDigitCharge,ite_eq_right (mem_erase.mp hj).1]
  rw [hsplit]
  have hOld : (∑ j∈P.erase 1,(((p^j:ℕ):ℚ)⁻¹)*harmonic (p-1))+
      firstDigitWeight p=primeDigitHarmonic p e := by
    unfold firstDigitWeight primeDigitHarmonic
    have h:=sum_erase_add P (fun j:ℕ=>(((p^j:ℕ):ℚ)⁻¹)*harmonic (p-1)) hmem
    simpa only [pow_one,div_eq_mul_inv,mul_comm] using h
  have hB:=primeDigitHarmonic_le_full p e hp
  have hFull:=fullPrimeDigitWeight_split hp
  unfold fullPrimeDigitWeight at hFull
  have hTail:(∑ j∈P.erase 1,(((p^j:ℕ):ℚ)⁻¹)*harmonic (p-1))≤firstDigitCostRate p:=by linarith
  rw [tightPrimeTail,ite_eq_left hp]
  apply add_le_add_right
  have hTR := (Rat.cast_le (K:=ℝ)).mpr hTail
  simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast] using hTR

end Erdos1189
