module
public import Erdos1189.PhysicalTableConstruction
public import Erdos1189.ScaledDivisorSupply
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Actual permitted multipliers for a pattern type, with the
paper's fixed smaller-power and total product cutoffs. -/
def actualPatternMultipliers (Y H:ℕ) (A:ConstructionType large u x) : Finset ℕ :=
  boundedBaseDivisors Y (min H (x/(∏ a∈A.val,u a)))

/-- Actual mandatory multipliers d=1 or d≤x/(U log x), restricted
to the permitted roster. -/
noncomputable def mandatoryPatternMultipliers (Y H:ℕ) (A:ConstructionType large u x) : Finset ℕ :=
  (actualPatternMultipliers Y H A).filter (fun d=>d=1 ∨
    (d:ℝ)≤(x:ℝ)/((∏ a∈A.val,(u a:ℝ))*Real.log (x:ℝ)))

noncomputable def actualTableMultipliers (Y H X V:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) :
    ConstructionSupportKey Q large u x h→Finset ℕ
  | .pattern A _=>actualPatternMultipliers Y H A
  | .root=>boundedBaseDivisors Y X∪requiredRootMultipliers Y O E
  | .code _ _=>boundedBaseDivisors Y X
  | .rootSwitch _=>boundedBaseDivisors Y X
  | .codePrime _ _ _=>boundedBaseDivisors Y X
  | .switchPrime _ _ _=>boundedBaseDivisors Y V

noncomputable def mandatoryTableMultipliers (Y H:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) :
    ConstructionSupportKey Q large u x h→Finset ℕ
  | .pattern A _=>mandatoryPatternMultipliers Y H A
  | .root=>requiredRootMultipliers Y O E
  | _=>∅

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] in
theorem actualTableMultipliers_mandatory_subset
    (Y H X V:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) :
    ∀ K:ConstructionSupportKey Q large u x h,
      mandatoryTableMultipliers Y H O E K⊆actualTableMultipliers Y H X V O E K := by
  intro K
  cases K with
  | pattern A f => exact Finset.filter_subset _ _
  | root => exact Finset.subset_union_right
  | code => exact Finset.empty_subset _
  | rootSwitch => exact Finset.empty_subset _
  | codePrime => exact Finset.empty_subset _
  | switchPrime => exact Finset.empty_subset _

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] in
theorem actualTableMultipliers_subset
    (Y H X V:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) (hH:H≤X) (hV:V≤X) :
    ∀ K:ConstructionSupportKey Q large u x h,
      actualTableMultipliers Y H X V O E K⊆
        boundedBaseDivisors Y X∪requiredRootMultipliers Y O E := by
  intro K
  cases K with
  | pattern A f =>
    exact (boundedBaseDivisors_mono le_rfl ((min_le_left _ _).trans hH)).trans Finset.subset_union_left
  | root=>exact Finset.Subset.rfl
  | code=>exact Finset.subset_union_left
  | rootSwitch=>exact Finset.subset_union_left
  | codePrime=>exact Finset.subset_union_left
  | switchPrime=>exact (boundedBaseDivisors_mono le_rfl hV).trans Finset.subset_union_left

variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] in
theorem actualTableMultipliers_capacity
    (Y H X V:ℕ) (O:Finset ℕ) (E:ℕ→ℕ)
    (hw:∀ A,(mandatoryPatternMultipliers Y H A).card≤w A ∧
      w A≤(actualPatternMultipliers Y H A).card)
    (hRoot:(requiredRootMultipliers Y O E).card≤root-b ∧
      root-b≤(boundedBaseDivisors Y X).card)
    (hCode:∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)
    (hRootSwitch:∀ i,t i-1≤(boundedBaseDivisors Y X).card)
    (hCodePrime:∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)
    (hSwitchPrime:D≤(boundedBaseDivisors Y V).card) :
    ∀ K:ConstructionSupportKey Q large u x h,
      (mandatoryTableMultipliers Y H O E K).card≤constructionKeyMultiplicity w root s t l D c W K ∧
      constructionKeyMultiplicity w root s t l D c W K≤(actualTableMultipliers Y H X V O E K).card := by
  intro K
  cases K with
  | pattern A f => exact hw A
  | root =>
    exact ⟨hRoot.1,hRoot.2.trans (Finset.card_le_card Finset.subset_union_left)⟩
  | code a v => exact ⟨Nat.zero_le _,hCode a v⟩
  | rootSwitch i => exact ⟨Nat.zero_le _,hRootSwitch i⟩
  | codePrime a q v => exact ⟨Nat.zero_le _,hCodePrime a q v⟩
  | switchPrime i j q => exact ⟨Nat.zero_le _,by
      change D-W j.val-(if j.val < i then 1 else 0)≤(boundedBaseDivisors Y V).card
      omega⟩

omit [Fintype I] [∀ a,Fintype (Q a)] in
/-- Product of actual bin-prime labels in a pattern type is bounded
by the product of its actual bin endpoints. -/
theorem pattern_key_product_le
    (p:ConstructionCoordinate I Q h b→ℕ)
    (hBin:∀ a q,p (.prime a q)≤u a)
    (A:ConstructionType large u x) (f:ConstructionTuple Q A) :
    (∏ i∈constructionKeySupport (.pattern A f),p i)≤∏ a∈A.val,u a := by
  classical
  unfold constructionKeySupport patternKeySupport
  rw [Finset.prod_image (fun a _ b _ he=>Subtype.ext (by injection he))]
  calc
    _ ≤ ∏ a∈A.val.attach,u a.val:=Finset.prod_le_prod (fun a _=>hBin a.val (f a))
    _ = _:=Finset.prod_attach A.val u

omit [Fintype I] [∀ a,Fintype (Q a)] in
/-- Every actual available multiplier gives a product through x,
using the true pattern product and the actual control support
products. The last switch-prime block uses its smaller cutoff V. -/
theorem actualTableMultiplier_cutoff
    (Y H X V:ℕ) (O:Finset ℕ) (E:ℕ→ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ)
    (hu:∀ a,0<u a)
    (hBin:∀ a q,p (.prime a q)≤u a)
    (hSquare:X*X≤x)
    (hRoot:p .root≤X) (hCode:∀ a v,p (.code a v)≤X)
    (hRootSwitch:∀ i,p .root*p (.switch i)≤X)
    (hCodePrime:∀ a q v,p (.code a v)*p (.prime a q)≤X)
    (hSwitchPrime:∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)
    (hRequired:∀ d∈requiredRootMultipliers Y O E,d≤X) :
    ∀ K:ConstructionSupportKey Q large u x h,∀ d∈actualTableMultipliers Y H X V O E K,
      (∏ i∈constructionKeySupport K,p i)*d≤x := by
  classical
  have hbase (d:ℕ) (hd:d∈boundedBaseDivisors Y X):d≤X:=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  intro K d hd
  cases K with
  | pattern A f =>
    have hcap:d≤x/(∏ a∈A.val,u a):=
      ((Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans (min_le_right _ _)
    have hprod:0<∏ a∈A.val,u a:=Finset.prod_pos (fun a _=>hu a)
    have hmul:d*(∏ a∈A.val,u a)≤x:=(Nat.le_div_iff_mul_le hprod).mp hcap
    exact (Nat.mul_le_mul_right d (pattern_key_product_le p hBin A f)).trans
      (by simpa [Nat.mul_comm] using hmul)
  | root =>
    have hdX:d≤X:=(Finset.mem_union.mp hd).elim (hbase d) (hRequired d)
    simpa [constructionKeySupport] using (Nat.mul_le_mul hRoot hdX).trans hSquare
  | code a v =>
    simpa [constructionKeySupport] using (Nat.mul_le_mul (hCode a v) (hbase d hd)).trans hSquare
  | rootSwitch i =>
    simpa [constructionKeySupport] using (Nat.mul_le_mul (hRootSwitch i) (hbase d hd)).trans hSquare
  | codePrime a q v =>
    simpa [constructionKeySupport] using (Nat.mul_le_mul (hCodePrime a q v) (hbase d hd)).trans hSquare
  | switchPrime i j q =>
    have hdV:d≤V:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hle:=Nat.mul_le_mul_left (p (.switch i)*p (.prime (large j.val) q)) hdV
    simpa [constructionKeySupport] using hle.trans (hSwitchPrime i j.val q)

end Erdos1189
