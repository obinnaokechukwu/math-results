module
public import Erdos1189.ActualPrimeBinRoster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

noncomputable def rawKeptPrimes (P:PrimeBinParameters) (a:RawPrimeBin P) : Finset ℕ :=
  if P.threshold≤(rawPrimeBin P a).card then roundedBin P.h P.h_pos (rawPrimeBin P a) else ∅

noncomputable def droppedBinPrimes (P:PrimeBinParameters) : Finset ℕ :=
  univ.biUnion fun a:RawPrimeBin P=>rawPrimeBin P a\rawKeptPrimes P a

noncomputable def primeBinReciprocal (B:Finset ℕ) : ℝ := ∑ p∈B,1/(p:ℝ)

theorem rawKeptPrimes_subset (P:PrimeBinParameters) (a:RawPrimeBin P) :rawKeptPrimes P a⊆rawPrimeBin P a := by
  unfold rawKeptPrimes
  split
  · exact roundedBin_subset _ _ _
  · exact empty_subset _

theorem primeBinReciprocal_mono {A B:Finset ℕ} (h:A⊆B) :primeBinReciprocal A≤primeBinReciprocal B :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>by positivity)

theorem primeBinReciprocal_nonneg (B:Finset ℕ) :0≤primeBinReciprocal B:=sum_nonneg (fun _ _=>by positivity)

/-- Every original prime in the range is reserved, dropped by the
actual finite pruning, or represented by one actual retained codeword. -/
theorem actualBinPrime_coverage (P:PrimeBinParameters) {p:ℕ} (hp:p.Prime)
    (hlo:P.lo<(p:ℝ)) (hhi:(p:ℝ)≤P.hi) :
    p∈P.reserve ∨ p∈droppedBinPrimes P ∨
        ∃ a:RetainedPrimeBin P,∃ q:RetainedPrimeCode P a,retainedPrimeLabel P a q=p := by
  classical
  by_cases hR:p∈P.reserve
  · exact Or.inl hR
  · obtain ⟨a,ha⟩:=rawPrimeBin_cover P hp hR hlo hhi
    by_cases hK:p∈rawKeptPrimes P a
    · have hT:P.threshold≤(rawPrimeBin P a).card:=by
        by_contra hn
        simp [rawKeptPrimes,hn] at hK
      let b:RetainedPrimeBin P:=⟨a,hT⟩
      have hB:p∈retainedPrimeSet P b:=by
        change p∈roundedBin P.h P.h_pos (rawPrimeBin P a)
        simpa only [rawKeptPrimes,ite_eq_left hT] using hK
      obtain ⟨q,hq⟩:=retainedPrimeLabel_surj P b hB
      exact Or.inr (Or.inr ⟨b,q,hq⟩)
    · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨ha,hK⟩⟩))

theorem rawPrimeBin_reciprocal_bounds (P:PrimeBinParameters) (a:RawPrimeBin P)
    (S:Finset ℕ) (hS:S⊆rawPrimeBin P a) :
    primeBinReciprocal S≤(S.card:ℝ)/P.lo := by
  unfold primeBinReciprocal
  have h:=sum_le_sum (fun p hp=>div_le_div_of_nonneg_left (by norm_num:0≤(1:ℝ)) P.lo_pos
    (rawPrimeBin_prime_range P a (hS hp)).2.2.1.le)
  calc
    _ ≤ ∑ _p∈S,1/P.lo:=h
    _ = _:=by simp [nsmul_eq_mul,div_eq_mul_inv]

theorem rawPrimeBin_discarded_loss (P:PrimeBinParameters) (a:RawPrimeBin P)
    (hT:(rawPrimeBin P a).card<P.threshold) :
    primeBinReciprocal (rawPrimeBin P a\rawKeptPrimes P a)≤(P.threshold:ℝ)/P.lo :=
  (rawPrimeBin_reciprocal_bounds P a _ sdiff_subset).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card sdiff_subset).trans hT.le) P.lo_pos.le)

/-- Every surviving bin loses at most β h/root(threshold) of its
actual reciprocal sum. The prime endpoint ratio is used in both
inequalities, avoiding an estimate from just the number of primes. -/
theorem rawPrimeBin_rounding_loss (P:PrimeBinParameters) (a:RawPrimeBin P)
    (hT:P.threshold≤(rawPrimeBin P a).card) :
    primeBinReciprocal (rawPrimeBin P a\rawKeptPrimes P a)≤
      P.β*((P.h:ℝ)/binRoot P.h P.threshold)*primeBinReciprocal (rawPrimeBin P a) := by
  let B:=rawPrimeBin P a
  let K:=B\roundedBin P.h P.h_pos B
  let e:=rawPrimeBinEnd P a
  have hm:0<B.card:=P.threshold_pos.trans_le hT
  obtain ⟨p,hp⟩:=card_pos.mp hm
  have hep:0<e:=((rawPrimeBin_prime_range P a hp).1.pos).trans_le (rawPrimeBin_end P a hp).1
  have he:0<(e:ℝ):=by exact_mod_cast hep
  have hβ:0<P.β:=by linarith [P.ratio_gt]
  have hRoot:0<binRoot P.h P.threshold:=binRoot_pos _ _ P.threshold_pos
  have hMono:binRoot P.h P.threshold≤binRoot P.h B.card:=by
    unfold binRoot
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hT) (by positivity)
  have hRatio:(P.h:ℝ)/binRoot P.h B.card≤(P.h:ℝ)/binRoot P.h P.threshold:=
    div_le_div_of_nonneg_left (by positivity) hRoot hMono
  have hCard: (K.card:ℝ)≤(P.h:ℝ)/binRoot P.h P.threshold*(B.card:ℝ):=
    (roundedBin_loss_card P.h P.h_pos B (card_pos.mp hm)).trans
      (mul_le_mul_of_nonneg_right hRatio (Nat.cast_nonneg _))
  have hUp:primeBinReciprocal K≤(K.card:ℝ)*(P.β/(e:ℝ)):=by
    unfold primeBinReciprocal
    calc
      _ ≤ ∑ p∈K,P.β/(e:ℝ):=sum_le_sum (fun p hp=>by
        have hpB:p∈B:=(mem_sdiff.mp hp).1
        have hp0:0<(p:ℝ):=by exact_mod_cast (rawPrimeBin_prime_range P a hpB).1.pos
        apply (div_le_div_iff₀ hp0 he).mpr
        simpa using (rawPrimeBin_end P a hpB).2)
      _ = _:=by simp [nsmul_eq_mul]
  have hLow:(B.card:ℝ)/(e:ℝ)≤primeBinReciprocal B:=by
    unfold primeBinReciprocal
    calc
      _ = ∑ _p∈B,1/(e:ℝ):=by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _:=sum_le_sum (fun p hp=>div_le_div_of_nonneg_left (by norm_num:0≤(1:ℝ))
        (by exact_mod_cast (rawPrimeBin_prime_range P a hp).1.pos) (by exact_mod_cast (rawPrimeBin_end P a hp).1))
  have hScale:0≤(P.h:ℝ)/binRoot P.h P.threshold:=by positivity
  have h1:=mul_le_mul_of_nonneg_right hCard (div_nonneg hβ.le he.le)
  have h2:=mul_le_mul_of_nonneg_left hLow (mul_nonneg hβ.le hScale)
  have heq:((P.h:ℝ)/binRoot P.h P.threshold*(B.card:ℝ))*(P.β/(e:ℝ))=
      P.β*((P.h:ℝ)/binRoot P.h P.threshold)*((B.card:ℝ)/(e:ℝ)):=by ring
  rw [heq] at h1
  simpa only [rawKeptPrimes,ite_eq_left hT,K,B] using hUp.trans (h1.trans h2)

/-- Summed finite loss from discarded and rounded bins. Together with
Mertens bound for the actual original range it gives the required o(1)
loss, once P's actual threshold and geometric count are substituted. -/
theorem actualBinPrime_loss (P:PrimeBinParameters) :
    primeBinReciprocal (droppedBinPrimes P)≤
      (Fintype.card (RawPrimeBin P):ℝ)*((P.threshold:ℝ)/P.lo)+
      P.β*((P.h:ℝ)/binRoot P.h P.threshold)*
        (∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a)) := by
  classical
  have hβ:0<P.β:=by linarith [P.ratio_gt]
  have hRoot:0<binRoot P.h P.threshold:=binRoot_pos _ _ P.threshold_pos
  have hRate:0≤P.β*((P.h:ℝ)/binRoot P.h P.threshold):=by positivity
  have hDis:Set.PairwiseDisjoint (↑(univ:Finset (RawPrimeBin P)))
      (fun a=>rawPrimeBin P a\rawKeptPrimes P a):=by
    intro a _ b _ hne
    exact (rawPrimeBin_disjoint P hne).mono sdiff_subset sdiff_subset
  unfold droppedBinPrimes primeBinReciprocal
  rw [sum_biUnion hDis]
  have hPoint (a:RawPrimeBin P) :primeBinReciprocal (rawPrimeBin P a\rawKeptPrimes P a)≤
      (P.threshold:ℝ)/P.lo+P.β*((P.h:ℝ)/binRoot P.h P.threshold)*primeBinReciprocal (rawPrimeBin P a):=by
    by_cases hT:P.threshold≤(rawPrimeBin P a).card
    · exact (rawPrimeBin_rounding_loss P a hT).trans (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) P.lo_pos.le))
    · exact (rawPrimeBin_discarded_loss P a (lt_of_not_ge hT)).trans
        (le_add_of_nonneg_right (mul_nonneg hRate (primeBinReciprocal_nonneg _)))
  change (∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a\rawKeptPrimes P a))≤
      (Fintype.card (RawPrimeBin P):ℝ)*((P.threshold:ℝ)/P.lo)+
      P.β*((P.h:ℝ)/binRoot P.h P.threshold)*(∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a))
  calc
    _ ≤ ∑ a:RawPrimeBin P,((P.threshold:ℝ)/P.lo+P.β*((P.h:ℝ)/binRoot P.h P.threshold)*primeBinReciprocal (rawPrimeBin P a)):=
      sum_le_sum (fun a _=>hPoint a)
    _ = _:=by rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]

end Erdos1189
