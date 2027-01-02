module
public import Erdos1189.ActualSmallCompatibleCount
public import Erdos1189.ConstructionMomentCounts
public import Erdos1189.ExceptionalMoment
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual joint finite sample with code history C and conditional
independent prime symbols. The code normalization and conditional
coordinate laws are supplied by the physical per-bin samples. -/
noncomputable def actualJointSampleMass {C P:Type*} [Fintype P]
    (p:P → ℕ) (codeMass:C → ℝ)
    (μ:C → ∀ q,Fin (p q) → ℝ) (z:C × Word p) : ℝ :=
  codeMass z.1*finiteProductMass (μ z.1) z.2

/-- The genuine common good small-code/prime sample exists before
all large choices. Conditional high moments are the actual retained
large-part fibre counts. The union is over the actual large-part
product roster, of cardinal at most x, and the code sample is averaged
without conditioning on any later choices. -/
theorem actual_common_good_sample {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    {C:Type*} [Fintype C]
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (codeMass:C → ℝ) (hc:∀ c,0≤codeMass c) (hct:∑ c,codeMass c=1)
    (μ:C → ∀ q:ConstructionPrime I Q,Fin (p q.1 q.2) → ℝ)
    (hm:∀ c q z,0≤μ c q z) (ht:∀ c q,∑ z:Fin (p q.1 q.2),μ c q z=1)
    (v:C → ConstructionPrime I Q → ℝ) (hv:∀ c q,0≤v c q)
    (hval:∀ c q z,μ c q z≤v c q)
    (m:ℕ) (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprod:∀ r∈retainedPatterns R,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H L:ℝ) (hH:0≤H) (hL:0<L)
    (hmoment:∀ c,(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+∑ q,v c q))^(m*h)≤H)
    (hbound:(x:ℝ)*H/L^m<1) :
    let J:= (retainedPatterns R).image (patternLargePrimeSet (Q:=Q) (w:=w))
    ((∑ z:C × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
      if (∃ j:↥J,L<(((smallCompatiblePatterns p R a z.2).filter
        (fun r=>patternLargePrimeSet r=j.val)).card:ℝ))
      then actualJointSampleMass (fun q:ConstructionPrime I Q=>p q.1 q.2) codeMass μ z else 0)≤(x:ℝ)*H/L^m) ∧
    ∃ z:C × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
      0<actualJointSampleMass (fun q:ConstructionPrime I Q=>p q.1 q.2) codeMass μ z ∧
      ∀ J:Finset (ConstructionPrime I Q),
        (((smallCompatiblePatterns p R a z.2).filter (fun r=>patternLargePrimeSet r=J)).card:ℝ)≤L := by
  let P:=ConstructionPrime I Q
  let p':P → ℕ:=fun q=>p q.1 q.2
  let T:=retainedPatterns R
  let J:=T.image (patternLargePrimeSet (Q:=Q) (w:=w))
  let Mass:=actualJointSampleMass p' codeMass μ
  let X:↥J → (C×Word p') → ℝ:=fun j z=>
    (((smallCompatiblePatterns p R a z.2).filter (fun r=>patternLargePrimeSet r=j.val)).card:ℝ)
  have hJ:J.card≤x := by
    apply bounded_prime_supports_card p' hprime hinj
    intro K hK
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hK
    exact hprod r hr
  have hMass (z:C×Word p'):0≤Mass z :=
    mul_nonneg (hc z.1) (finiteProductMass_nonneg _ (hm z.1) z.2)
  have hTotal:∑ z:C×Word p',Mass z=1 := by
    rw [Fintype.sum_prod_type]
    unfold Mass actualJointSampleMass
    simp only [←Finset.mul_sum]
    have he (c:C):∑ w:Word p',finiteProductMass (μ c) w=1 :=
      finiteProductMass_total _ (ht c)
    simp only [he,mul_one,hct]
  have hcond (j:↥J) (c:C):
      (∑ z:Word p',finiteProductMass (μ c) z*(X j (c,z))^m)≤H := by
    have hx (z:Word p') :
        X j (c,z)= matchingPatternCount
          (fun r:↥(T.filter (fun r=>patternLargePrimeSet r=j.val))=>patternSmallPrimeSet r.val)
          (fun r q=>a (.inl r.val) (.prime q.1 q.2)) z :=
      (actual_small_compatible_count p R a z j.val).symm
    simp only [hx]
    exact (actual_pattern_moment T j.val p' (fun r q=>a (.inl r) (.prime q.1 q.2))
      h m hcard (μ c) (hm c) (ht c) (v c) (hv c) (hval c)).trans (hmoment c)
  have hM (j:↥J):(∑ z:C×Word p',Mass z*(X j z)^m)≤H := by
    rw [Fintype.sum_prod_type]
    exact average_conditional_moment codeMass (fun c z=>finiteProductMass (μ c) z) (fun z:Word p'=>
      (((smallCompatiblePatterns p R a z).filter (fun r=>patternLargePrimeSet r=j.val)).card:ℝ))
      hc hct m H (hcond j)
  have hbad := common_exception_bound Mass hMass X (fun j z=>by unfold X;positivity) m hL hM
  have hbadGlobal:(∑ z:C×Word p',if (∃ j:↥J,L<X j z) then Mass z else 0)≤(x:ℝ)*H/L^m := by
    have hJr:(Fintype.card (↥J):ℝ)≤(x:ℝ):=by simpa only [Fintype.card_coe] using (show (J.card:ℝ)≤(x:ℝ) by exact_mod_cast hJ)
    exact hbad.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJr hH) (pow_nonneg hL.le _))
  refine ⟨hbadGlobal,?_⟩
  have hsmall:(∑ z:C×Word p',if (∃ j:↥J,L<X j z) then Mass z else 0)<1 :=
    hbadGlobal.trans_lt hbound
  have hex:∃ z:C×Word p',0<Mass z ∧ ∀ j:↥J,X j z≤L := by
    by_contra hn
    have he (z:C×Word p'):(if (∃ j:↥J,L<X j z) then Mass z else 0)=Mass z := by
      by_cases h:∃ j:↥J,L<X j z
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        symm
        exact le_antisymm (le_of_not_gt (fun hp=>hn ⟨z,hp,fun j=>le_of_not_gt (fun hj=>h ⟨j,hj⟩)⟩)) (hMass z)
    simp only [he,hTotal,lt_irrefl] at hsmall
  obtain ⟨z,hz,hgood⟩:=hex
  refine ⟨z,hz,?_⟩
  intro K
  by_cases hK:K∈J
  · exact hgood ⟨K,hK⟩
  · have hzero:(smallCompatiblePatterns p R a z.2).filter (fun r=>patternLargePrimeSet r=K)=∅ := by
      ext r
      constructor
      · intro hr
        obtain ⟨hr',he⟩:=Finset.mem_filter.mp hr
        have hrT:r∈T:=((mem_compatibleRows _ _ _ _ _ _).mp hr').1
        exact False.elim (hK (Finset.mem_image.mpr ⟨r,hrT,he⟩))
      · simp
    rw [hzero,Finset.card_empty,Nat.cast_zero]
    exact hL.le

end Erdos1189
