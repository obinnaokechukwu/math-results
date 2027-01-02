module
public import Erdos1189.ActiveFreeAlphabetBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The original free weight cap and sum for one active test. Every
free restricted prime is outside the active tested bins, hence has
at least D real code survivors and no switch-prime exclusions. Every
free unrestricted prime has at least P/(8h) symbols. The restricted
roster has at most b actual primes. -/
theorem active_free_weight_bound {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (hD:0<D) (hW:∀ j,0<W j ∧ W j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q')
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C) :
    let fixed:=activeFixedPrimes p R a code i
    let F:=allLargePrimes large\fixed
    let ω:=fun q:ConstructionPrime I Q=>2/((availableAfterActive p R a code i y q).card:ℝ)
    (∀ q∈F,ω q≤C) ∧
      (∑ q∈F,ω q)≤2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)) := by
  let fixed:=activeFixedPrimes p R a code i
  let F:=allLargePrimes large\fixed
  let A:=F.filter (fun q=>4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card<p q.1 q.2)
  let ω:=fun q:ConstructionPrime I Q=>2/((availableAfterActive p R a code i y q).card:ℝ)
  have hAr:A.card≤b :=
    restricted_large_roster_card p R a code A
      (fun q hq=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq=>(Finset.mem_filter.mp hq).2) hunique
  have hre (q:ConstructionPrime I Q) (hq:q∈A):ω q≤2/(D:ℝ) := by
    have hh:=Finset.mem_filter.mp hq
    have hqF:=Finset.mem_sdiff.mp hh.1
    have ht:∀ j:{j:Fin b // j≤ i},large j.val≠q.1 := by
      intro j hj
      exact hqF.2 (Finset.mem_filter.mpr ⟨hqF.1,⟨j,hj⟩,hh.2⟩)
    unfold ω
    rw [availableAfterActive_untested p R a code i y q ht]
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hD)
      (by exact_mod_cast hd q hqF.1)
  have hun (q:ConstructionPrime I Q) (hq:q∈F) (hn:q∉A):ω q≤16*(h:ℝ)/(p q.1 q.2:ℝ) := by
    have hnr:p q.1 q.2≤4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card :=
      Nat.le_of_not_gt (fun hr=>hn (Finset.mem_filter.mpr ⟨hq,hr⟩))
    have hL:=active_unrestricted_large_bound p R a code i y q (hP q (Finset.mem_sdiff.mp hq).1) hnr
    have hLr:(p q.1 q.2:ℝ)≤8*(h:ℝ)*(availableAfterActive p R a code i y q).card:=by exact_mod_cast hL
    have hpos:0<((availableAfterActive p R a code i y q).card:ℝ):=by
      exact_mod_cast Finset.card_pos.mpr (active_large_available_nonempty p R a code i y hD hW hd q (Finset.mem_sdiff.mp hq).1)
    unfold ω
    apply (div_le_div_iff₀ hpos (by exact_mod_cast hp q :0<(p q.1 q.2:ℝ))).2
    nlinarith
  refine ⟨?_,?_⟩
  · intro q hq
    by_cases ha:q∈A
    · exact (hre q ha).trans hC
    · exact (hun q hq ha).trans (hCP q (Finset.mem_sdiff.mp hq).1)
  · have hrow (q:ConstructionPrime I Q) (hq:q∈F):ω q≤
        16*(h:ℝ)/(p q.1 q.2:ℝ)+(if q∈A then 2/(D:ℝ) else 0) := by
      by_cases hr:q∈A
      · rw [ite_eq_left hr]
        have hn:0≤16*(h:ℝ)/(p q.1 q.2:ℝ):=by positivity
        exact (hre q hr).trans (le_add_of_nonneg_left hn)
      · rw [ite_eq_right hr,add_zero]
        exact hun q hq hr
    calc
      _ ≤ ∑ q∈F,(16*(h:ℝ)/(p q.1 q.2:ℝ)+(if q∈A then 2/(D:ℝ) else 0)) :=
        Finset.sum_le_sum hrow
      _ = (∑ q∈F,16*(h:ℝ)/(p q.1 q.2:ℝ))+(A.card:ℝ)*(2/(D:ℝ)) := by
        rw [Finset.sum_add_distrib]
        have he:F.filter (fun q=>q∈A)=A:=by ext q;simp [A]
        rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hs:(∑ q∈F,16*(h:ℝ)/(p q.1 q.2:ℝ))≤
            16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)) := by
          calc
            _ ≤ ∑ q:ConstructionPrime I Q,16*(h:ℝ)/(p q.1 q.2:ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by positivity)
            _ = _ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro q _;ring
        have hAr':(A.card:ℝ)≤(b:ℝ):=by exact_mod_cast hAr
        have hb:=mul_le_mul_of_nonneg_right hAr' (by positivity:0≤2/(D:ℝ))
        calc
          _ ≤ 16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+(b:ℝ)*(2/(D:ℝ)) := add_le_add hs hb
          _ = _ := by ring

end Erdos1189
