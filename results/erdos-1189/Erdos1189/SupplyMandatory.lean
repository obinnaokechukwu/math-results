module
public import Erdos1189.SupplyPhysicalRoster
public import Erdos1189.SupplyMultipleLoss
public import Erdos1189.SupplyRoughCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

theorem supplyTupleRoster_rough (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) (hu:∀ a q,p (.prime a q)≤u a)
    (Y:ℕ) (hy:∀ a q,Y<p (.prime a q)) :
    ∀ n∈supplyTupleRoster (large:=large) (u:=u) (x:=x) p,
      0<n∧n≤x∧∀ q∈n.primeFactors,Y<q := by
  intro n hn
  obtain ⟨j,_,rfl⟩:=mem_image.mp hn
  have hpos:0<supplyTupleValue p j:=prod_pos fun i _=>(hPrime i).pos
  refine ⟨hpos,(supplyTupleValue_upper p hu j).trans j.1.property.2,?_⟩
  intro q hq
  have hqp:=Nat.prime_of_mem_primeFactors hq
  have hD:=Nat.dvd_of_mem_primeFactors hq
  change q∣∏ i∈patternKeySupport (h:=h) j,p i at hD
  obtain ⟨i,hi,hd⟩:=(hqp.prime.dvd_finsetProd_iff p).mp hD
  obtain ⟨a,_,rfl⟩:=mem_image.mp hi
  have he:q=p (.prime a.val (j.2 a)):=(Nat.dvd_prime (hPrime _)).mp hd |>.resolve_left hqp.ne_one
  rw [he]
  exact hy _ _

/-- Literal mandatory cardinal estimate: unit multipliers give one
integer per actual tuple, all other mandatory rows are distinct
integers at most x/log x. -/
theorem supplyMandatory_card (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) (hu:∀ a q,p (.prime a q)≤u a) (hx:2≤x) :
    ((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)≤
      ((supplyTupleRoster (large:=large) (u:=u) (x:=x) p).card:ℝ)+(x:ℝ)/Real.log (x:ℝ) := by
  let R:=supplyTupleRoster (large:=large) (u:=u) (x:=x) p
  let A:=Icc 1 ⌊(x:ℝ)/Real.log (x:ℝ)⌋₊
  have hx1:1<(x:ℝ):=by exact_mod_cast (show 1<x by omega)
  have hx0:0<(x:ℝ):=by linarith
  have hlog:0<Real.log (x:ℝ):=Real.log_pos hx1
  have hsub:supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p⊆R∪A:=by
    intro n hn
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hn
    have hd:=mem_filter.mp (mem_filter.mp hz).2
    rcases hd.2 with h1|h2
    · exact mem_union.mpr (Or.inl (by rw [h1,mul_one];exact mem_image_of_mem _ (mem_univ z.1)))
    · apply mem_union.mpr
      right
      have hD:=mem_filter.mp z.2.property
      have hd0:0<z.2.val:=(mem_Icc.mp hD.1).1
      have hP0:0<supplyTupleValue p z.1:=prod_pos fun i _=>(hPrime i).pos
      have hPU:=supplyTupleValue_upper p hu z.1
      have hU0:0<(∏ a∈z.1.1.val,(u a:ℝ)):=by exact_mod_cast hP0.trans_le hPU
      have hPU':(supplyTupleValue p z.1:ℝ)≤∏ a∈z.1.1.val,(u a:ℝ):=by exact_mod_cast hPU
      have h := (le_div_iff₀ (mul_pos hU0 hlog)).mp h2
      have hn:(supplyTupleValue p z.1:ℝ)*(z.2.val:ℝ)≤(x:ℝ)/Real.log (x:ℝ):=by
        apply (le_div_iff₀ hlog).mpr
        have hh:=mul_le_mul_of_nonneg_right hPU' (show 0≤(z.2.val:ℝ) by positivity)
        have hh' := mul_le_mul_of_nonneg_right hh hlog.le
        nlinarith
      exact mem_Icc.mpr ⟨Nat.mul_pos hP0 hd0,(Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hn)⟩
  have hc: (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card≤R.card+A.card:=
    (card_le_card hsub).trans (card_union_le R A)
  have hcR:((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)≤(R.card:ℝ)+(A.card:ℝ):=by exact_mod_cast hc
  have hA:(A.card:ℝ)≤(x:ℝ)/Real.log (x:ℝ):=by
    unfold A
    rw [Nat.card_Icc,Nat.add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  exact hcR.trans (add_le_add_right hA _)

omit [Fintype I] [∀ a,Fintype (Q a)] in
/-- Bin comparability and bounded type length give the true lower
tuple product ratio, not a surrogate endpoint product. -/
theorem supplyTupleValue_lower (p:ConstructionCoordinate I Q h b→ℕ)
    (_hPrime:∀ i,(p i).Prime) (θ:ℝ) (hθ:0≤θ)
    (hU:∀ a q,(u a:ℝ)≤(1+θ)*(p (.prime a q):ℝ))
    (hLen:∀ A:ConstructionType large u x,A.val.card≤h)
    (j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x)) :
    (∏ a∈j.1.val,(u a:ℝ))≤(1+θ)^h*(supplyTupleValue p j:ℝ) := by
  rw [←prod_attach j.1.val,←univ_eq_attach j.1.val,supplyTupleValue_eq_product,Nat.cast_prod]
  calc
    _ ≤ ∏ a:↥j.1.val,(1+θ)*(p (.prime a.val (j.2 a)):ℝ) := by
      apply Finset.prod_le_prod₀
      · intro a _;positivity
      · intro a _
        exact hU a.val (j.2 a)
    _ = (1+θ)^j.1.val.card*(∏ a:↥j.1.val,(p (.prime a.val (j.2 a)):ℝ)) := by
      rw [prod_mul_distrib]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (hLen j.1)) (by positivity)

/-- Genuine harmonic retention: every omitted integer is above
x/((1+θ)^h log x), so the missing mass is bounded by its actual harmonic
tail. -/
theorem supplyMandatory_mass_loss (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) (hu:∀ a q,p (.prime a q)≤u a) (hx:2≤x)
    (θ:ℝ) (hθ:0≤θ) (hU:∀ a q,(u a:ℝ)≤(1+θ)*(p (.prime a q):ℝ))
    (hLen:∀ A:ConstructionType large u x,A.val.card≤h)
    (hThreshold:1≤(x:ℝ)/((1+θ)^h*Real.log (x:ℝ)))
    (hThresholdUpper:(x:ℝ)/((1+θ)^h*Real.log (x:ℝ))≤x) :
    reciprocalMass (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p)-
      reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p)≤
      1+Real.log ((1+θ)^h)+Real.log (Real.log (x:ℝ)) := by
  let T:=supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p\supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p
  let a:ℝ:=(x:ℝ)/((1+θ)^h*Real.log (x:ℝ))
  have hx1:1<(x:ℝ):=by exact_mod_cast (show 1<x by omega)
  have hx0:0<(x:ℝ):=by linarith
  have hlog:0<Real.log (x:ℝ):=Real.log_pos hx1
  have hC:0<(1+θ)^h:=by positivity
  have hTail:∀ n∈T,a<(n:ℝ)∧n≤x:=by
    intro n hn
    have hh:=mem_sdiff.mp hn
    have hX: n≤x:=(supplyFullModuli_valid Y H p hPrime hu n hh.1).2
    refine ⟨?_,hX⟩
    obtain ⟨z,_,rfl⟩:=mem_image.mp hh.1
    have hd:z.2.val∉mandatoryPatternMultipliers Y H z.1.1:=by
      intro hd
      exact hh.2 (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩)
    have hnot:¬((z.2.val:ℝ)≤(x:ℝ)/((∏ a∈z.1.1.val,(u a:ℝ))*Real.log (x:ℝ))):=by
      intro hD
      exact hd (mem_filter.mpr ⟨z.2.property,Or.inr hD⟩)
    have hP:=supplyTupleValue_lower p hPrime θ hθ hU hLen z.1
    have hpos:0<supplyTupleValue p z.1:=prod_pos fun i _=>(hPrime i).pos
    have hU0:0<∏ a∈z.1.1.val,(u a:ℝ):=by
      have hh:=supplyTupleValue_upper p hu z.1
      exact_mod_cast hpos.trans_le hh
    have hhD: (x:ℝ)<(z.2.val:ℝ)*((∏ a∈z.1.1.val,(u a:ℝ))*Real.log (x:ℝ)):=
      (div_lt_iff₀ (mul_pos hU0 hlog)).mp (lt_of_not_ge hnot)
    have hb:=mul_le_mul_of_nonneg_left hP (show 0≤(z.2.val:ℝ) by positivity)
    have hb' := mul_le_mul_of_nonneg_right hb hlog.le
    unfold a
    apply (div_lt_iff₀ (mul_pos hC hlog)).mpr
    push_cast
    nlinarith
  have hMass:=supply_upper_tail_mass x a hThreshold hThresholdUpper T hTail
  have hDiff:=sum_sdiff (f:=fun n:ℕ=>1/(n:ℝ)) (supplyMandatory_subset (large:=large) (u:=u) (x:=x) Y H p)
  change reciprocalMass T+reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p)=
      reciprocalMass (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p) at hDiff
  unfold a at hMass
  rw [Real.log_div hx0.ne' (mul_ne_zero hC.ne' hlog.ne'),Real.log_mul hC.ne' hlog.ne'] at hMass
  linarith

end Erdos1189
