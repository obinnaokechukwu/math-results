module
public import Erdos1189.ConstructionSizeChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators
open Filter

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

omit [Fintype I] in
theorem constructionTuple_card (A:ConstructionType large u x) :
    Fintype.card (ConstructionTuple Q A)=∏ a∈A.val,Fintype.card (Q a) := by
  unfold ConstructionTuple
  rw [Fintype.card_pi,Finset.univ_eq_attach]
  exact Finset.prod_attach A.val (fun a=>Fintype.card (Q a))

omit [Fintype I] in
/-- For a type meeting at least three bins, three factors of
1/log x are retained, not a bound on only an abstract step. -/
theorem constructionTuple_three_log_bound (A:ConstructionType large u x)
    (L C:ℝ) (hL:0<L) (hC:0≤C) (hCL:C≤L) (hA:3≤A.val.card)
    (hBins:∀ a∈A.val,(Fintype.card (Q a):ℝ)≤C/L*(u a:ℝ)) :
    (Fintype.card (ConstructionTuple Q A):ℝ)≤C^3*(x:ℝ)/L^3 := by
  rw [constructionTuple_card,Nat.cast_prod]
  have hRate0:0≤C/L:=div_nonneg hC hL.le
  have hRate1:C/L≤1:=(div_le_iff₀ hL).mpr (by simpa using hCL)
  have hx:(∏ a∈A.val,(u a:ℝ))≤x:=by
    exact_mod_cast A.property.2
  calc
    _ ≤ ∏ a∈A.val,C/L*(u a:ℝ):=
      Finset.prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) hBins
    _ = (C/L)^A.val.card*(∏ a∈A.val,(u a:ℝ)):=by
      rw [Finset.prod_mul_distrib,Finset.prod_const]
    _ ≤ (C/L)^3*(x:ℝ):=
      mul_le_mul (pow_le_pow_of_le_one hRate0 hRate1 hA) hx
        (Finset.prod_nonneg (fun _ _=>Nat.cast_nonneg _)) (pow_nonneg hRate0 _)
    _ = _ := by ring

omit [Fintype I] in
/-- For one or two bins use the actual endpoint product and no
logarithmic saving assumption on multiplicity. -/
theorem constructionTuple_small_bound (A:ConstructionType large u x)
    (B:ℝ) (hBins:∀ a∈A.val,Fintype.card (Q a)≤u a)
    (hProd:(∏ a∈A.val,(u a:ℝ))≤B) :
    (Fintype.card (ConstructionTuple Q A):ℝ)≤B := by
  rw [constructionTuple_card,Nat.cast_prod]
  exact (Finset.prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _)
    (fun a ha=>Nat.cast_le.mpr (hBins a ha))).trans hProd

/-- The actual signed full size change is at most the number of
new original pattern tuples. This is valid even for negative steps. -/
theorem construction_size_positive_bound (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) (root:ℕ) (s:I→Fin h→ℕ)
    (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ)
    (hCap:∀ j,constructionWstar (increaseType w A) j+1≤D) (B:ℝ)
    (hB:(Fintype.card (ConstructionTuple Q A):ℝ)≤B) :
    (Fintype.card (ConstructionRow (increaseType w A) root s t l D c
      (constructionWstar (increaseType w A))):ℝ) ≤
    (Fintype.card (ConstructionRow w root s t l D c (constructionWstar w)):ℝ)+B := by
  have h:=construction_size_increment (Q:=Q) w A root s t l D c hCap
  have hInt:
      (Fintype.card (ConstructionRow (increaseType w A) root s t l D c
      (constructionWstar (increaseType w A))):ℤ) ≤
      (Fintype.card (ConstructionRow w root s t l D c (constructionWstar w)):ℤ)+
        (Fintype.card (ConstructionTuple Q A):ℤ):=by
    have hn:0≤((b-(constructionLast A).val):ℕ)*(Fintype.card (Q (large (constructionLast A))):ℤ):=by positivity
    omega
  have hReal:
      (Fintype.card (ConstructionRow (increaseType w A) root s t l D c
      (constructionWstar (increaseType w A))):ℝ) ≤
      (Fintype.card (ConstructionRow w root s t l D c (constructionWstar w)):ℝ)+
        (Fintype.card (ConstructionTuple Q A):ℝ):=by exact_mod_cast hInt
  exact hReal.trans (add_le_add (le_refl _) hB)

/-- A fixed power saving beats three missing logarithmic savings. -/
theorem small_type_log_savings_eventually (η:ℝ) (hη:0<η) :
    ∀ᶠ x:ℝ in atTop,x^(1-2*η)≤x/(Real.log x)^3 := by
  let e:ℝ:=2*η/3
  have he:0<e:=by dsimp [e];positivity
  have hsmall:∀ᶠ x:ℝ in atTop,‖Real.log x‖≤(1:ℝ)*‖x^e‖:=
    (isLittleO_log_rpow_atTop he).bound (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),hsmall] with x hx hsmall
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (Real.rpow_pos_of_pos hx0 _),one_mul] at hsmall
  have hh:(Real.log x)^3≤(x^e)^3:=pow_le_pow_left₀ hl.le hsmall _
  have hpow:(x^e)^3=x^(2*η):=by rw [←Real.rpow_mul_natCast hx0.le];congr 1;dsimp [e];ring
  rw [hpow] at hh
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  have hmul:=mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx0.le (1-2*η))
  have heq:x^(1-2*η)*x^(2*η)=x:=by rw [←Real.rpow_add hx0];ring_nf;norm_num
  exact hmul.trans_eq heq

/-- The actual positive-step bound of the manuscript is eventually
smaller than the gap-free optional interval. -/
theorem log_step_fits_optional_interval (C:ℝ) (_hC:0≤C) :
    ∀ᶠ x:ℝ in atTop,C*x/(Real.log x)^3≤x/(8*(Real.log x)^2) := by
  have hlog:=Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (8*C))
  filter_upwards [eventually_gt_atTop (1:ℝ),hlog] with x hx hl
  have hl0:0<Real.log x:=Real.log_pos hx
  apply (div_le_div_iff₀ (pow_pos hl0 _) (mul_pos (by norm_num) (sq_pos_of_pos hl0))).mpr
  have hh:8*C≤Real.log x:=(le_max_right _ _).trans hl
  have hmul:=mul_le_mul_of_nonneg_right hh (by positivity : 0≤x*(Real.log x)^2)
  nlinarith only [hmul]

end Erdos1189
