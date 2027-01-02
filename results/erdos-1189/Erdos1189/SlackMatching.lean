module
public import Erdos1189.ActualReciprocalMatching
public import Erdos1189.FixedSizeTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- A digit-block roster retains the actual rows for each digit of the lcm.
Unlike a bound on just their total weight, it can be restricted to any
subset after discarding selected moduli. -/
structure ActualSlackMatching (S : Finset ℕ) where
  block : Digit (commonPeriod S) → Finset ℕ
  block_subset : ∀ i,block i⊆S
  block_card : ∀ i,(block i).card=digitAlphabet (commonPeriod S) i-1
  block_div : ∀ i n,n∈block i→digitAlphabet (commonPeriod S) i^digitLevel (commonPeriod S) i∣n
  disjoint : Set.PairwiseDisjoint (↑(univ:Finset (Digit (commonPeriod S)))) block
  total_card : ((univ:Finset (Digit (commonPeriod S))).biUnion block).card=primePowerCost (commonPeriod S)

theorem actual_slack_matching (S:Finset ℕ) (hI:Irreducible S) : Nonempty (ActualSlackMatching S) := by
  classical
  let N:=commonPeriod S
  let p:=digitAlphabet N
  let U:Finset (Digit N):=univ
  have hR : RowIrreducible p (modulusSupport N) S := (irreducible_iff_primeDigit S hI.1.1).mp hI
  have hM:=match_digitCopies_omit p (digitAlphabet_ge_two N) (modulusSupport N) S hR 0
  have hUsed : usedDigits (modulusSupport N) S=U:=usedDigits_commonPeriod S hI.1.1
  rw [hUsed] at hM
  obtain ⟨f,hf,hrel⟩:=hM
  let g:digitCopies p U→ℕ:=fun c=>(f c).val
  have hg:Function.Injective g:=fun a b he=>hf (Subtype.ext he)
  let e:Digit N→U:=fun i=>⟨i,mem_univ _⟩
  let B:Digit N→Finset ℕ:=fun i=>matchedDigitBlock p U g (e i)
  have hcard:∀ i,(B i).card=p i-1:=fun i=>matchedDigitBlock_card p U g hg (e i)
  have hdis:Set.PairwiseDisjoint (↑(univ:Finset (Digit N))) B := by
    intro i hi j hj hij
    apply matchedDigitBlock_disjoint p U g hg (mem_coe.mpr (mem_univ (e i))) (mem_coe.mpr (mem_univ (e j)))
    exact fun h=>hij (congrArg Subtype.val h)
  refine ⟨⟨B,?_,hcard,?_,hdis,?_⟩⟩
  · intro i n hn
    change n∈matchedDigitBlock p U g (e i) at hn
    obtain ⟨j,_,rfl⟩:=mem_image.mp hn
    exact (mem_erase.mp (f _).property).2
  · intro i n hn
    change n∈matchedDigitBlock p U g (e i) at hn
    obtain ⟨j,_,rfl⟩:=mem_image.mp hn
    exact (mem_modulusSupport N _ i).mp (hrel _)
  · rw [Finset.card_biUnion hdis]
    simp only [hcard]
    exact digitCost_univ N

/-- Removing all matched blocks leaves exactly the Simpson slack. -/
theorem ActualSlackMatching.unmatched_card {S:Finset ℕ} (M:ActualSlackMatching S) :
    (S\((univ:Finset (Digit (commonPeriod S))).biUnion M.block)).card=S.card-primePowerCost (commonPeriod S) := by
  classical
  have hSub : (univ:Finset (Digit (commonPeriod S))).biUnion M.block⊆S:=by
    intro n hn
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hn
    exact M.block_subset i hi
  rw [card_sdiff_of_subset hSub,M.total_card]

theorem reciprocalMass_card_div_bound (R:Finset ℕ) (D:ℝ) (hD:0<D)
    (hR:∀ n∈R,D≤(n:ℝ)) : reciprocalMass R≤(R.card:ℝ)/D := by
  unfold reciprocalMass
  calc
    _≤∑ n∈R,1/D:=sum_le_sum fun n hn=>one_div_le_one_div_of_le hD (hR n hn)
    _=_:=by simp [nsmul_eq_mul,div_eq_mul_inv]

/-- Residual mass is bounded by unmatched rows and the sum of the actual
digit-block restrictions, not by a newly chosen matching. -/
theorem residual_mass_matching {S R:Finset ℕ} (hRS:R⊆S) (M:ActualSlackMatching S)
    (D:ℝ) (hD:0<D) (hR:∀ n∈R,D≤(n:ℝ))
    (hd : ((S.card-primePowerCost (commonPeriod S):ℕ):ℝ)≤D) :
    reciprocalMass R≤1+∑ i:Digit (commonPeriod S),reciprocalMass (R∩M.block i) := by
  classical
  let N:=commonPeriod S
  let B:Finset ℕ:=(univ:Finset (Digit N)).biUnion M.block
  have hCard : (R\B).card≤S.card-primePowerCost N:=by
    rw [←M.unmatched_card]
    exact card_le_card (fun n hn=>mem_sdiff.mpr ⟨hRS (mem_sdiff.mp hn).1,(mem_sdiff.mp hn).2⟩)
  have hDmass:reciprocalMass (R\B)≤1:=by
    refine (reciprocalMass_card_div_bound _ D hD (fun n hn=>hR n (mem_sdiff.mp hn).1)).trans ?_
    apply (div_le_iff₀ hD).mpr
    rw [one_mul]
    exact (show ((R\B).card:ℝ)≤((S.card-primePowerCost N:ℕ):ℝ) by exact_mod_cast hCard).trans hd
  have hBi : (univ:Finset (Digit N)).biUnion (fun i=>R∩M.block i)=R∩B:=by
    ext n
    simp [B,mem_inter]
  have hDisjoint:Set.PairwiseDisjoint (↑(univ:Finset (Digit N))) (fun i=>R∩M.block i):=by
    intro i hi j hj hij
    exact (M.disjoint hi hj hij).mono inter_subset_right inter_subset_right
  have hSum:reciprocalMass (R∩B)=∑ i:Digit N,reciprocalMass (R∩M.block i):=by
    rw [←hBi]
    unfold reciprocalMass
    rw [Finset.sum_biUnion hDisjoint]
  have hEq:reciprocalMass (R\B)+reciprocalMass (R∩B)=reciprocalMass R:=by
    unfold reciprocalMass
    rw [←Finset.sum_union (Finset.disjoint_sdiff_inter R B),Finset.sdiff_union_inter]
  rw [hSum] at hEq
  linarith

end Erdos1189
