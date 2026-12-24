module
public import TuranConvex.ManuscriptActualPolynomialSupportCoefficientGap
public import TuranConvex.FiniteSupportNormalGapSum
public import TuranConvex.ManuscriptUnitHalfspaceBodyFromBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Actual all-orders even-polynomial support path. The original finite
Taylor sum is activated for both signs on one common interval, with
the exact normal map, strict normal gap and injectivity. -/
public theorem manuscript_actual_polynomial_support_family
    (d m : ℕ) (P : Fin m→MvPolynomial (Fin d) ℝ)
    (he : ∀ j,∀ z : Fin d→ℝ,MvPolynomial.eval (fun i=>-z i) (P j)=MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let p := fun j (x:E)=>MvPolynomial.eval x.ofLp (P j)
    let G := fun j=>compareShapeVariation_polynomialTangentGradient d (P j)
    let h := fun (s:ℝ) (x:E)=>1+∑ j:Fin m,s^(j.val+1)*p j x
    let X := fun (s:ℝ) (x:E)=>x+∑ j:Fin m,s^(j.val+1) • (p j x • x+G j x)
    let K := fun s:ℝ=>{z:E | ∀ θ:S,inner ℝ z θ.val≤h s θ.val}
    ∃ δ>0,∀ s:ℝ,|s|<δ→
      IsCompact (K s) ∧ Convex ℝ (K s) ∧ (∀ x∈K s,-x∈K s) ∧
      (interior (K s)).Nonempty ∧ closedBall (0:E) (1/2)⊆K s ∧ K s⊆closedBall 0 2 ∧
      (∀ θ:S,X s θ.val∈K s ∧ inner ℝ (X s θ.val) θ.val=h s θ.val ∧
        sSup ((fun z:E=>inner ℝ z θ.val) '' K s)=h s θ.val) ∧
      (∀ θ ω:S,(1/2)*(1-inner ℝ θ.val ω.val)≤h s θ.val-inner ℝ (X s ω.val) θ.val ∧
        h s θ.val-inner ℝ (X s ω.val) θ.val≤(3/2)*(1-inner ℝ θ.val ω.val)) ∧
      Function.Injective (fun θ:S=>X s θ.val) := by
  classical
  intro E S p G h X K
  let Y := fun j (x:E)=>p j x • x+G j x
  have hCoeff (j:Fin m) : ∃ B C:ℝ,0≤B ∧ 0≤C ∧ (∀ θ:S,|p j θ.val|≤B) ∧
      (∀ θ:S,inner ℝ (Y j θ.val) θ.val=p j θ.val) ∧
      ∀ θ ω:S,|p j θ.val-inner ℝ (Y j ω.val) θ.val|≤C*(1-inner ℝ ω.val θ.val) :=
    manuscript_actual_polynomial_support_coefficient_gap d (P j) (he j)
  choose B C hB hC hVal hOwn hErr using hCoeff
  obtain ⟨δ,hδ,hSum⟩ := finite_support_normal_gap_sum m B C hB hC
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hBounds (θ:S): 1/2≤h s θ.val ∧ h s θ.val≤2 :=
    (hSum s hs (fun j=>p j θ.val) (fun _=>0) 0 (fun j=>hVal j θ)
      le_rfl (fun j=>by simp)).1
  have hEven (x:E):h s (-x)=h s x := by
    change 1+∑ j:Fin m,s^(j.val+1)*MvPolynomial.eval (fun i=>-x.ofLp i) (P j)=
      1+∑ j:Fin m,s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    simp only [he]
  have hLin (θ ω:E):inner ℝ (X s ω) θ=inner ℝ ω θ+
      ∑ j:Fin m,s^(j.val+1)*inner ℝ (Y j ω) θ := by
    dsimp only [X,Y]
    rw [inner_add_left,sum_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left]
  have hn (θ:S): ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have hGap (θ ω:S) : (1/2)*(1-inner ℝ ω.val θ.val)≤
      h s θ.val-inner ℝ (X s ω.val) θ.val := by
    have hc : inner ℝ ω.val θ.val≤1 := by
      simpa only [hn ω,hn θ,mul_one] using
        ((le_abs_self (inner ℝ ω.val θ.val)).trans (abs_real_inner_le_norm ω.val θ.val))
    have hh := (hSum s hs (fun j=>p j θ.val)
      (fun j=>p j θ.val-inner ℝ (Y j ω.val) θ.val)
      (1-inner ℝ ω.val θ.val) (fun j=>hVal j θ) (sub_nonneg.mpr hc)
      (fun j=>hErr j θ ω)).2
    rw [hLin]
    change (1/2)*(1-inner ℝ ω.val θ.val)≤
      (1+∑ j:Fin m,s^(j.val+1)*p j θ.val)-
        (inner ℝ ω.val θ.val+∑ j:Fin m,s^(j.val+1)*inner ℝ (Y j ω.val) θ.val)
    simp only [mul_sub,Finset.sum_sub_distrib] at hh
    linarith
  have hGapUpper (θ ω:S) : h s θ.val-inner ℝ (X s ω.val) θ.val ≤
      (3/2)*(1-inner ℝ ω.val θ.val) := by
    have hc : inner ℝ ω.val θ.val≤1 := by
      simpa only [hn ω,hn θ,mul_one] using
        ((le_abs_self (inner ℝ ω.val θ.val)).trans (abs_real_inner_le_norm ω.val θ.val))
    have hh := (hSum s hs (fun j=>p j θ.val)
      (fun j=> -(p j θ.val-inner ℝ (Y j ω.val) θ.val))
      (1-inner ℝ ω.val θ.val) (fun j=>hVal j θ) (sub_nonneg.mpr hc)
      (fun j=>by rw [abs_neg]; exact hErr j θ ω)).2
    rw [hLin]
    change (1+∑ j:Fin m,s^(j.val+1)*p j θ.val)-
        (inner ℝ ω.val θ.val+∑ j:Fin m,s^(j.val+1)*inner ℝ (Y j ω.val) θ.val)
      ≤(3/2)*(1-inner ℝ ω.val θ.val)
    simp only [mul_neg,Finset.sum_neg_distrib,mul_sub,Finset.sum_sub_distrib] at hh
    linarith
  have hIn (ω:S):X s ω.val∈K s := by
    intro θ
    have hc : inner ℝ ω.val θ.val≤1 := by
      simpa only [hn ω,hn θ,mul_one] using
        ((le_abs_self (inner ℝ ω.val θ.val)).trans (abs_real_inner_le_norm ω.val θ.val))
    linarith [hGap θ ω]
  have hAtt (θ:S):inner ℝ (X s θ.val) θ.val=h s θ.val := by
    rw [hLin,real_inner_self_eq_norm_sq,hn θ,one_pow]
    change 1+∑ j:Fin m,s^(j.val+1)*inner ℝ (Y j θ.val) θ.val=
      1+∑ j:Fin m,s^(j.val+1)*p j θ.val
    simp only [hOwn]
  have hSup (θ:S):sSup ((fun z:E=>inner ℝ z θ.val) '' K s)=h s θ.val := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_,⟨_,hIn θ,rfl⟩⟩
      · rintro x ⟨z,hz,rfl⟩
        exact hz θ
    · have hBound : BddAbove ((fun z:E=>inner ℝ z θ.val) '' K s) :=
        ⟨h s θ.val,by rintro x ⟨z,hz,rfl⟩; exact hz θ⟩
      exact le_csSup hBound ⟨X s θ.val,hIn θ,hAtt θ⟩
  have hInject : Function.Injective (fun θ:S=>X s θ.val) := by
    intro θ ω hEq
    change X s θ.val=X s ω.val at hEq
    apply Subtype.ext
    have ht := hGap θ ω
    rw [← hEq,hAtt θ,sub_self] at ht
    have hh : (1 : ℝ) ≤ (inner ℝ ω.val θ.val) := by linarith
    have hdist : ‖θ.val-ω.val‖^2=2*(1-inner ℝ ω.val θ.val) := by
      rw [norm_sub_sq_real,hn θ,hn ω,real_inner_comm ω.val θ.val]
      ring
    have hn2 : ‖θ.val-ω.val‖^2=0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn2))
  obtain ⟨hComp,hConv,hSym,hInt,hHalf,hTop⟩ :=
    manuscript_unit_halfspace_body_from_bounds (h s) hEven
      (fun x hx=>hBounds ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩)
  refine ⟨hComp,hConv,hSym,hInt,hHalf,hTop,fun θ=>⟨hIn θ,hAtt θ,hSup θ⟩,?_,hInject⟩
  intro θ ω
  rw [real_inner_comm ω.val θ.val]
  exact ⟨hGap θ ω,hGapUpper θ ω⟩

end TuranConvex
