module
public import Erdos1189.SmallBinUniquePrime
public import Erdos1189.IndependentBinEvents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

section Sample
variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}
variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
variable {Code:I → Type*} [∀ a,Fintype (Code a)] [∀ a,DecidableEq (Code a)]
variable (T:∀ a:I,Finset (Code a))
variable (p:∀ a,Q a → ℕ)
variable (small:Finset I)
variable (t:∀ a,Q a → Option (↥(T a)))
variable (R:∀ a q,Finset (Fin (p a q)))
variable (S:∀ a q,Code a → Finset (Fin (p a q)))

/-- Independently and uniformly choose the actual selected codeword
in each retained bin. Large-bin dummy code choices are harmless
because the common good event depends only on small symbols. -/
noncomputable def globalCodeMass (z:∀ a,↥(T a)) : ℝ :=
  finiteProductMass (fun a (_:↥(T a))=>1/((T a).card:ℝ)) z

omit [DecidableEq I] [∀ a,Fintype (Code a)] [∀ a,DecidableEq (Code a)] in
theorem globalCodeMass_nonneg (z:∀ a,↥(T a)) :
    0≤globalCodeMass T z :=
  finiteProductMass_nonneg _ (fun _ _=>by positivity) z

omit [∀ a,Fintype (Code a)] [∀ a,DecidableEq (Code a)] in
theorem globalCodeMass_total (hT:∀ a,(T a).Nonempty) :
    ∑ z:∀ a,↥(T a),globalCodeMass T z=1 := by
  apply finiteProductMass_total
  intro a
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hs:((T a).card:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr (hT a)))
  exact mul_one_div_cancel hs

/-- Conditional prime symbol mass. Only small bins use the actual
reserved/unreserved alphabets. Large prime symbols here are independent
uniform dummies, not the later physical large-prime choices. -/
noncomputable def globalSymbolMass (z:∀ a,↥(T a)) (q:Σ a:I,Q a) :
    Fin (p q.1 q.2) → ℝ :=
  if q.1∈small then
    uniformDigitMass (reservedAlphabet (t q.1 q.2) (R q.1 q.2)
      (fun y:↥(T q.1)=>S q.1 q.2 y.val) (z q.1))
  else uniformDigitMass Finset.univ

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
theorem globalSymbolMass_nonneg (z:∀ a,↥(T a)) (q:Σ a:I,Q a) (v:Fin (p q.1 q.2)) :
    0≤globalSymbolMass T p small t R S z q v := by
  unfold globalSymbolMass
  split <;> exact uniformDigitMass_nonneg _ _

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
theorem globalSymbolMass_total (hp:∀ a q,0<p a q)
    (hA:∀ a∈small,∀ q z,
      (reservedAlphabet (t a q) (R a q) (fun y:↥(T a)=>S a q y.val) z).Nonempty)
    (z:∀ a,↥(T a)) (q:Σ a:I,Q a) :
    ∑ v:Fin (p q.1 q.2),globalSymbolMass T p small t R S z q v=1 := by
  unfold globalSymbolMass
  by_cases hq:q.1∈small
  · simp only [hq,ite_true]
    exact uniformDigitMass_total _ (Finset.card_pos.mpr (hA q.1 hq q.2 (z q.1)))
  · simp only [hq,ite_false]
    exact uniformDigitMass_total _ (by simpa only [Finset.card_univ,Fintype.card_fin] using hp q.1 q.2)

/-- A weight of 1 is permitted for each genuinely restricted small
prime; all other primes cost at most 8h/p. Counting these extra ones
over at most the number of bins only changes the polylog factor. -/
noncomputable def globalMomentWeight (h:ℕ) (z:∀ a,↥(T a)) (q:Σ a:I,Q a) : ℝ :=
  8*(h:ℝ)/(p q.1 q.2:ℝ)+
    if q.1∈small ∧ t q.1 q.2=some (z q.1) then 1 else 0

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
theorem globalMomentWeight_nonneg (h:ℕ) (z:∀ a,↥(T a)) (q:Σ a:I,Q a) :
    0≤globalMomentWeight T p small t h z q := by
  unfold globalMomentWeight
  split <;> positivity

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
theorem globalMomentWeight_bound (h:ℕ) (hh:0<h) (n:I → ℕ)
    (hn:∀ a,0<n a) (hP:∀ a∈small,∀ q,16*h*n a≤p a q)
    (_hp:∀ a q,0<p a q)
    (hR:∀ a∈small,∀ q,(R a q).card≤2)
    (hFree:∀ a∈small,∀ q (z:↥(T a)),t a q≠some z→p a q≤4*h*(S a q z.val).card)
    (z:∀ a,↥(T a)) (q:Σ a:I,Q a) (v:Fin (p q.1 q.2)) :
    globalSymbolMass T p small t R S z q v≤globalMomentWeight T p small t h z q := by
  unfold globalSymbolMass globalMomentWeight
  by_cases hs:q.1∈small
  · rw [ite_eq_left hs]
    by_cases hr:t q.1 q.2=some (z q.1)
    · rw [ite_eq_left ⟨hs,hr⟩,reservedAlphabet,ite_eq_left hr]
      unfold uniformDigitMass
      have hnon:0≤8*(h:ℝ)/(p q.1 q.2:ℝ):=by positivity
      split
      · rename_i hm
        have hpR:1≤((R q.1 q.2).card:ℝ):=by exact_mod_cast (Finset.card_pos.mpr ⟨v,hm⟩)
        have hle:1/((R q.1 q.2).card:ℝ)≤1:=
          (div_le_iff₀ (by linarith :0<((R q.1 q.2).card:ℝ))).2 (by simpa using hpR)
        linarith
      · positivity
    · rw [ite_eq_right (fun hh=>hr hh.2),reservedAlphabet,ite_eq_right hr,add_zero]
      exact uniform_unrestricted_bound _ _ hh (hn q.1) (hP q.1 hs q.2)
        (hFree q.1 hs q.2 (z q.1) hr) (hR q.1 hs q.2) v
  · rw [ite_eq_right hs,ite_eq_right (fun hh=>hs hh.1),add_zero]
    simp only [uniformDigitMass,Finset.mem_univ,ite_true,Finset.card_univ,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hhr:1≤(h:ℝ):=by exact_mod_cast hh
    linarith

omit [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
/-- The restricted-prime indicators have at most one nonzero
coordinate per small bin, by the actual chosen code's unique prime. -/
theorem globalMomentWeight_sum (h:ℕ) (z:∀ a,↥(T a))
    (hunique:∀ a∈small,∀ q q' (z:↥(T a)),t a q=some z → t a q'=some z → q=q') :
    (∑ q:Σ a:I,Q a,globalMomentWeight T p small t h z q)≤
      8*(h:ℝ)*(∑ q:Σ a:I,Q a,1/(p q.1 q.2:ℝ))+(small.card:ℝ) := by
  let F:Finset (Σ a:I,Q a):=Finset.univ.filter (fun q=>q.1∈small ∧ t q.1 q.2=some (z q.1))
  have hF:F.card≤small.card := by
    apply Finset.card_le_card_of_injOn Sigma.fst
    · intro q hq
      exact (Finset.mem_filter.mp hq).2.1
    · intro q hq q' hq' he
      obtain ⟨a,i⟩:=q
      obtain ⟨a',i'⟩:=q'
      dsimp at he
      subst a'
      have h1:=(Finset.mem_filter.mp hq).2
      have h2:=(Finset.mem_filter.mp hq').2
      have hi:=hunique a h1.1 i i' (z a) h1.2 h2.2
      subst i'
      rfl
  unfold globalMomentWeight
  rw [Finset.sum_add_distrib]
  have he: (∑ q:Σ a:I,Q a,if q.1∈small ∧ t q.1 q.2=some (z q.1) then (1:ℝ) else 0)=
      (F.card:ℝ) := by
    rw [←Finset.sum_filter]
    simp [F]
  rw [he]
  have hsum:(∑ q:Σ a:I,Q a,8*(h:ℝ)/(p q.1 q.2:ℝ))=
      8*(h:ℝ)*(∑ q:Σ a:I,Q a,1/(p q.1 q.2:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsum]
  have hFr:(F.card:ℝ)≤(small.card:ℝ):=by exact_mod_cast hF
  linarith

omit [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
/-- Every positive conditional product sample uses actual small
code-surviving symbols. The reserved branch is supported inside its
real restricted alphabet; the unreserved branch removes reservations
from the genuine survivors. -/
theorem globalSmall_sample_support
    (hsub:∀ a∈small,∀ q z,t a q=some z → R a q⊆S a q z.val)
    (z:∀ a,↥(T a)) (v:∀ q:Σ a:I,Q a,Fin (p q.1 q.2))
    (hpos:0<finiteProductMass (globalSymbolMass T p small t R S z) v)
    (q:Σ a:I,Q a) (hq:q.1∈small) :
    v q∈S q.1 q.2 (z q.1).val := by
  have hmem:v q∈reservedAlphabet (t q.1 q.2) (R q.1 q.2)
      (fun y:↥(T q.1)=>S q.1 q.2 y.val) (z q.1) := by
    by_contra h
    have hz:globalSymbolMass T p small t R S z q (v q)=0:=by
      simp [globalSymbolMass,hq,uniformDigitMass,h]
    unfold finiteProductMass at hpos
    rw [Finset.prod_eq_zero (Finset.mem_univ q) hz] at hpos
    exact (lt_irrefl _ hpos)
  by_cases hr:t q.1 q.2=some (z q.1)
  · rw [reservedAlphabet,ite_eq_left hr] at hmem
    exact hsub q.1 hq q.2 (z q.1) hr hmem
  · rw [reservedAlphabet,ite_eq_right hr] at hmem
    exact (Finset.mem_sdiff.mp hmem).1

end Sample
end Erdos1189
