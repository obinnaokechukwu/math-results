module
public import Erdos1189.RelaxedSmoothLower
public import Erdos1189.SlackDigitSum
public import Erdos1189.ReciprocalExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

noncomputable def slackResidual (S:Finset ℕ) (D:ℕ) (Y:ℝ) : Finset ℕ :=
  S.filter (fun n=>D<n ∧ n≤S.card ∧ (∀ p∈n.primeFactors,(p:ℝ)≤Y) ∧
    ∀ p∈n.primeFactors,Real.sqrt (D:ℝ)<(p:ℝ)→p^2<n)

theorem slack_discard_bound (S:Finset ℕ) (hI:Irreducible S) (D:ℕ) (Y:ℝ)
    (hk:0<Real.log (S.card:ℝ)) (hY:Real.sqrt (S.card:ℝ)≤Y)
    (hYsq:Y^2=(S.card:ℝ)*Real.log (S.card:ℝ)) :
    reciprocalMass S≤reciprocalMass (slackResidual S D Y)+reciprocalMass (availableModuli D)+
      (∑ p∈primeListInterval (Real.sqrt (D:ℝ)) Y,cutoffHarmonic p/(p:ℝ))+
      1+cutoffHarmonic S.card*(2/Real.log (S.card:ℝ)) := by
  classical
  let k:=S.card
  let Q:=(periodWindow S k).filter (fun p:ℕ=>(k:ℝ)*Real.log (k:ℝ)<(p:ℝ)^2)
  let P:=primeListInterval (Real.sqrt (D:ℝ)) Y
  let B:=P.biUnion (fun p=>largeMultiples (p*p) p)
  let T:=S.filter (fun n=>k<n)
  let L:=Q.biUnion (largeMultiples k)
  let R:=slackResidual S D Y
  have hY0:0≤Y:=(Real.sqrt_nonneg _).trans hY
  have hk0:0<(k:ℝ):=by
    by_contra! h
    have he:k=0:=by exact_mod_cast (le_antisymm h (Nat.cast_nonneg k))
    change 0<Real.log (k:ℝ) at hk
    simp [he] at hk
  have hCover:S⊆R∪availableModuli D∪B∪T∪L:=by
    intro n hn
    have hn2:=hI.1.1 n hn
    have hn0:n≠0:=by omega
    by_cases hnk:k<n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hnk⟩))
    have hnk':n≤k:=le_of_not_gt hnk
    by_cases hCut:∀ p∈n.primeFactors,(p:ℝ)≤Y
    · by_cases hSq:∀ p∈n.primeFactors,Real.sqrt (D:ℝ)<(p:ℝ)→p^2<n
      · by_cases hd:D<n
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hd,hnk',hCut,hSq⟩))))
        · have hnD:n≤D:=le_of_not_gt hd
          have hAv:n∈availableModuli D:=by
            rw [availableModuli_sdiff,mem_sdiff]
            refine ⟨mem_Icc.mpr ⟨hn2,hnD⟩,?_⟩
            intro hBad
            obtain ⟨p,hP,hM⟩:=mem_biUnion.mp hBad
            have hp: p.Prime:=(mem_filter.mp hP).2.1
            have hpd: p∣n:=((mem_largeMultiples hp.pos).mp hM).2.2
            have hplarge:Real.sqrt (D:ℝ)<(p:ℝ):=by
              have hs: D<p^2:=by simpa only [pow_two] using (mem_filter.mp hP).2.2
              exact (Real.sqrt_lt (Nat.cast_nonneg D) (by positivity)).mpr (by exact_mod_cast hs)
            have hpn:=hp.mem_primeFactors hpd hn0
            have hsq:=hSq p hpn hplarge
            have hDsq : D<p^2 := by simpa only [pow_two] using (mem_filter.mp hP).2.2
            omega
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hAv)))
      · push Not at hSq
        obtain ⟨p,hp,hlarge,hsmall⟩:=hSq
        have hpp:=Nat.prime_of_mem_primeFactors hp
        have hP:p∈P:=(primeListInterval_mem (Real.sqrt_nonneg _) hY0).mpr ⟨hpp,hlarge,hCut p hp⟩
        have hM:n∈largeMultiples (p*p) p:=(mem_largeMultiples hpp.pos).mpr
          ⟨by omega,by simpa [pow_two] using hsmall,Nat.dvd_of_mem_primeFactors hp⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hP,hM⟩)))
    · push Not at hCut
      obtain ⟨p,hp,hpY⟩:=hCut
      have hpp:=Nat.prime_of_mem_primeFactors hp
      have hpd:=Nat.dvd_of_mem_primeFactors hp
      have hpk:p≤k:=(Nat.le_of_dvd (by omega) hpd).trans hnk'
      have hpY':Y<(p:ℝ):=hpY
      have hpsq:Y^2<(p:ℝ)^2:=pow_lt_pow_left₀ hpY' hY0 (by decide)
      have hlarge: k<p^2:=by
        have hs:Real.sqrt (k:ℝ)<(p:ℝ):=hY.trans_lt hpY'
        have hsq: (Real.sqrt (k:ℝ))^2<(p:ℝ)^2:=pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide)
        rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
        exact_mod_cast hsq
      have hbig:p∈largePrimes k:=mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,hpk⟩,hpp,by simpa only [pow_two] using hlarge⟩
      have hQ:p∈Q := mem_filter.mpr ⟨mem_inter.mpr ⟨hbig,hpp.mem_primeFactors (hpd.trans (modulus_dvd_period hn)) (period_pos hI.1.1).ne'⟩,by rwa [hYsq] at hpsq⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hQ,(mem_largeMultiples hpp.pos).mpr ⟨by omega,hnk',hpd⟩⟩)
  have hT:reciprocalMass T≤1:=by
    refine (reciprocalMass_card_div_bound T (k:ℝ) hk0 (fun n hn=>by exact_mod_cast (mem_filter.mp hn).2.le)).trans ?_
    exact (div_le_iff₀ hk0).mpr (by rw [one_mul];exact_mod_cast card_filter_le S _)
  have hB:reciprocalMass B≤∑ p∈P,cutoffHarmonic p/(p:ℝ):=by
    refine (reciprocalMass_biUnion_le P _).trans (sum_le_sum ?_)
    intro p hp
    have hp' := ((primeListInterval_mem (Real.sqrt_nonneg _) hY0).mp hp).1
    rw [largeMultiples_mass hp'.pos,Nat.mul_div_cancel _ hp'.pos]
  have hL:reciprocalMass L≤cutoffHarmonic k*(2/Real.log (k:ℝ)):=by
    refine (reciprocalMass_biUnion_le Q _).trans ?_
    have hBound:(∑ p∈Q,reciprocalMass (largeMultiples k p))≤cutoffHarmonic k*(∑ p∈Q,(p:ℝ)⁻¹):=by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hp':p.Prime:=(mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).2.1
      rw [largeMultiples_mass hp'.pos,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold cutoffHarmonic
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans (Nat.div_le_self _ _)⟩
      · intros;positivity
    exact hBound.trans (mul_le_mul_of_nonneg_left (periodWindow_large_mass S hI hk) (by unfold cutoffHarmonic;positivity))
  have hMass:reciprocalMass S≤reciprocalMass R+reciprocalMass (availableModuli D)+reciprocalMass B+reciprocalMass T+reciprocalMass L:=by
    refine (reciprocalMass_mono hCover).trans ?_
    have h1:=reciprocalMass_union_le R (availableModuli D)
    have h2:=reciprocalMass_union_le (R∪availableModuli D) B
    have h3:=reciprocalMass_union_le (R∪availableModuli D∪B) T
    have h4:=reciprocalMass_union_le (R∪availableModuli D∪B∪T) L
    linarith
  change _≤reciprocalMass R+reciprocalMass (availableModuli D)+(∑ p∈P,cutoffHarmonic p/(p:ℝ))+1+cutoffHarmonic k*(2/Real.log (k:ℝ))
  linarith

end Erdos1189
