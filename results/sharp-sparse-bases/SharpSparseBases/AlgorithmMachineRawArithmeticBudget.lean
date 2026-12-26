module
public import SharpSparseBases.AlgorithmMachineRawAuxiliarySource
public import SharpSparseBases.AlgorithmMachineWeightedWidthMajorant
public import SharpSparseBases.AlgorithmMachineTwoWidthMajorant
public import SharpSparseBases.AlgorithmMachineGridRawWidth
public import SharpSparseBases.AlgorithmMachineAxisGuardWidth
import Mathlib.Tactic

/-! Common explicit arithmetic padding budget. All four actual source
component bounds are included verbatim. The small-guard dimension bound
X=(S+1)^(2h) and an extra sum-of-labels allowance occur in the budget;
cross-products, cross-sums and four-factor comparisons are charged
with explicit factor eight bit headroom, rather than quietly assuming
that individual operand fit gives product fit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArithmeticBudget

def X (h S:ℕ):ℕ:=(S+1)^(2*h)
def weightedBudget (h S:ℕ):ℕ:=WeightedWidthMajorant.P_weighted h S
def twoBudget (S:ℕ):ℕ:=TwoWidthMajorant.P_h2 S
def gridBudget (h S:ℕ):ℕ:=GridJobs.gridRawWord (h-2) (8*h) S
def pivotBudget (h S:ℕ):ℕ:=AxisCompactWidth.pivotWidth (h-2) S (X h S)
def baseBudget (h S:ℕ):ℕ:=
  weightedBudget h S+twoBudget S+gridBudget h S+pivotBudget h S+h*X h S+S+8
def P_common (h S:ℕ):ℕ:=8*baseBudget h S+16

theorem components (h S:ℕ):
    weightedBudget h S≤baseBudget h S ∧ twoBudget S≤baseBudget h S ∧
    gridBudget h S≤baseBudget h S ∧ pivotBudget h S≤baseBudget h S ∧
    h*X h S+S≤baseBudget h S:=by unfold baseBudget;omega
theorem base_pos (h S:ℕ):0<baseBudget h S:=by unfold baseBudget;omega
theorem base_le (h S:ℕ):baseBudget h S≤P_common h S:=by unfold P_common;omega
theorem cross_headroom (h S:ℕ):4*baseBudget h S+2≤P_common h S:=by unfold P_common;omega
theorem two_job_dims_headroom (h S:ℕ) {V:ℕ} (hV:V≤twoBudget S):
    twoBudget S+V≤P_common h S:=by
  obtain ⟨_,h2,_,_,_⟩:=components h S
  have hp:=cross_headroom h S
  omega

theorem operand_fit (h S x a:ℕ) (ha:a≤baseBudget h S) (hx:x<2^a):x<2^P_common h S:=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (ha.trans (base_le h S)))
theorem product_fit (h S a b:ℕ) (ha:a<2^baseBudget h S) (hb:b<2^baseBudget h S):
    a*b<2^P_common h S:=by
  have hp:a*b≤2^(baseBudget h S+baseBudget h S):=by rw [pow_add];exact Nat.mul_le_mul ha.le hb.le
  exact hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by have H:=cross_headroom h S;omega))
theorem cross_sum_fit (h S a b c d:ℕ) (ha:a<2^baseBudget h S) (hb:b<2^baseBudget h S)
    (hc:c<2^baseBudget h S) (hd:d<2^baseBudget h S):
    a*b+c*d<2^P_common h S:=by
  have h1:a*b≤2^(2*baseBudget h S):=by
    rw [two_mul,pow_add];exact Nat.mul_le_mul ha.le hb.le
  have h2:c*d≤2^(2*baseBudget h S):=by
    rw [two_mul,pow_add];exact Nat.mul_le_mul hc.le hd.le
  have hp:a*b+c*d≤2^(2*baseBudget h S+1):=by rw [pow_succ];omega
  exact hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by have H:=cross_headroom h S;omega))
theorem four_product_fit (h S a b c d:ℕ) (ha:a<2^baseBudget h S) (hb:b<2^baseBudget h S)
    (hc:c<2^baseBudget h S) (hd:d<2^baseBudget h S):
    a*b*c*d<2^P_common h S:=by
  have hp:a*b*c*d≤2^(4*baseBudget h S):=by
    calc _≤2^baseBudget h S*2^baseBudget h S*2^baseBudget h S*2^baseBudget h S:=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) hc.le) hd.le
         _=_:=by rw [←pow_add,←pow_add,←pow_add];congr 1;omega
  exact hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by have H:=cross_headroom h S;omega))

theorem chosen_components (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    let S:=RawPadding.compactSize N m sizes qs
    let w:=RawPadding.chooseWidth (P_common h) N m sizes qs
    weightedBudget h S≤w ∧ twoBudget S≤w ∧ gridBudget h S≤w ∧ pivotBudget h S≤w ∧
      P_common h S≤w:=by
  intro S w
  have hw:P_common h S≤w:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h1,h2,h3,h4,_⟩:=components h S
  have hb:baseBudget h S≤w:=(base_le h S).trans hw
  exact ⟨h1.trans hb,h2.trans hb,h3.trans hb,h4.trans hb,hw⟩

/-- Actual compact input including arbitrary rational axis costs uses
the same common polynomial budget on the *augmented* compact size. -/
def weightedWidth {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request)
    (fr:Fin (d+2)→Fraction):ℕ:=
  RawPadding.chooseWidth (fun _=>P_common (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr)) N qs.length sizes qs

theorem weighted_components {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let S:=AxisCompactWidth.augmentedSize N qs.length sizes qs fr
    let w:=weightedWidth N sizes qs fr
    weightedBudget (d+2) S≤w ∧ twoBudget S≤w ∧ gridBudget (d+2) S≤w ∧ pivotBudget (d+2) S≤w ∧
      P_common (d+2) S≤w:=by
  intro S w
  have hw:P_common (d+2) S≤w:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h1,h2,h3,h4,_⟩:=components (d+2) S
  have hb:baseBudget (d+2) S≤w:=(base_le (d+2) S).trans hw
  exact ⟨h1.trans hb,h2.trans hb,h3.trans hb,h4.trans hb,hw⟩

theorem weighted_padding_bound {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let S:=AxisCompactWidth.augmentedSize N qs.length sizes qs fr
    let w:=weightedWidth N sizes qs fr
    RawSmallPrep.size w N qs.length sizes (SparseExpand.encodeBinary w qs)+
      (((AxisCompactWidth.rawNumbers fr).map (bits w)).flatMap FieldParse.wire).length≤
      (2*(P_common (d+2) S+(2*(d+2)+4)*S+(d+2)+3)+3)*S:=by
  intro S w
  have hW:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) S) N qs.length sizes qs
  have hS:RawPadding.compactSize N qs.length sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hwidth:w≤P_common (d+2) S+(2*(d+2)+4)*S+(d+2)+3:=by
    exact hW.trans (by have hh:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have h1:=RawPadding.padded_size_bound w N qs.length sizes qs
  have h2:=AxisCompactWidth.padded_cost_bound fr w
  have hsum:=Nat.add_le_add h1 h2
  rw [←Nat.mul_add] at hsum
  have hF:RawPadding.factor w≤2*(P_common (d+2) S+(2*(d+2)+4)*S+(d+2)+3)+3:=by
    unfold RawPadding.factor
    omega
  exact hsum.trans (Nat.mul_le_mul_right S hF)


theorem weighted_source_fits {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let w:=weightedWidth N sizes qs fr
    AxisClearedWeights.common fr<2^w ∧
      (∀i,AxisClearedWeights.cleared fr i<2^w) ∧
      (∀i,(fr i).numerator.toNat<2^w) ∧ (∀i,(fr i).denominator<2^w):=by
  intro w
  let S:=AxisCompactWidth.augmentedSize N qs.length sizes qs fr
  obtain ⟨_,_,_,hp,_⟩:=weighted_components N sizes qs fr
  have hAxis:AxisSelectedWeight.sourceWidth d S≤pivotBudget (d+2) S:=by
    unfold pivotBudget AxisCompactWidth.pivotWidth
    simp only [Nat.add_sub_cancel]
    omega
  have hExp:(2:ℕ)^(AxisSelectedWeight.sourceWidth d S)≤2^w:=Nat.pow_le_pow_right (by decide) (hAxis.trans hp)
  obtain ⟨hD,hC,hN,hDen⟩:=AxisCompactWidth.source_fits N qs.length sizes qs fr
  exact ⟨hD.trans_le hExp,fun i=>(hC i).trans_le hExp,fun i=>(hN i).trans_le hExp,fun i=>(hDen i).trans_le hExp⟩

theorem pivot_cross_common {C:ℕ} (d S s B W:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C)))
    (hC:C≤X (d+2) S) (hs:s≤X (d+2) S) (hm:ms.length≤X (d+2) S)
    (hB:B≤(X (d+2) S+d+1)*2^AxisSelectedWeight.sourceWidth d S)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S):
    s*(PivotInteger.costNum s B W ms.length*PivotInteger.coverageNum s U ms)<2^P_common (d+2) S:=by
  have hp:=AxisCompactWidth.pivot_cross_bound d S (X (d+2) S) s B W U ms hC hs hm hB hW
  have he:AxisCompactWidth.pivotWidth d S (X (d+2) S)=pivotBudget (d+2) S:=by simp [pivotBudget]
  rw [he] at hp
  obtain ⟨_,_,_,hpB,_⟩:=components (d+2) S
  exact operand_fit _ _ _ _ hpB hp


theorem list_sum_bound (xs:List ℕ) (B:ℕ) (h:∀x∈xs,x≤B):xs.sum≤xs.length*B:=by
  induction xs with
  | nil=>simp
  | cons a as ih=>
    have h1:=h a (by simp)
    have h2:=ih (fun x hx=>h x (by simp [hx]))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem cleared_box_sum_fit (d S:ℕ) (xs:List ℕ)
    (hL:xs.length≤(d+2)*X (d+2) S) (hW:∀x∈xs,x<2^AxisSelectedWeight.sourceWidth d S):
    xs.sum<2^baseBudget (d+2) S:=by
  let A:=AxisSelectedWeight.sourceWidth d S
  let L:=(d+2)*X (d+2) S
  have h1:xs.sum≤L*2^A:=(list_sum_bound xs (2^A) (fun x hx=>(hW x hx).le)).trans
    (Nat.mul_le_mul_right _ hL)
  have h2:L*2^A≤2^(L+A):=by rw [pow_add];exact Nat.mul_le_mul_right _ (AxisCompactWidth.nat_le_pow L)
  have h3:L+A<baseBudget (d+2) S:=by
    unfold baseBudget pivotBudget AxisCompactWidth.pivotWidth L A
    simp only [Nat.add_sub_cancel]
    omega
  exact h1.trans_lt (h2.trans_lt (Nat.pow_lt_pow_right (by decide) h3))

theorem covered_count_fit (h S C:ℕ) (hh:0<h) (hC:C≤X h S):
    C<2^baseBudget h S:=by
  have h1:X h S<baseBudget h S:=by
    have he:X h S≤h*X h S:=Nat.le_mul_of_pos_left _ hh
    unfold baseBudget
    omega
  exact (hC.trans (AxisCompactWidth.nat_le_pow _)).trans_lt (Nat.pow_lt_pow_right (by decide) h1)

theorem actual_candidate_cross_fit (d S:ℕ) (costs₁ costs₂:List ℕ) (marks₁ marks₂:ℕ)
    (hL₁:costs₁.length≤(d+2)*X (d+2) S) (hL₂:costs₂.length≤(d+2)*X (d+2) S)
    (hW₁:∀x∈costs₁,x<2^AxisSelectedWeight.sourceWidth d S)
    (hW₂:∀x∈costs₂,x<2^AxisSelectedWeight.sourceWidth d S)
    (hm₁:marks₁≤X (d+2) S) (hm₂:marks₂≤X (d+2) S):
    costs₁.sum*marks₂<2^P_common (d+2) S ∧ costs₂.sum*marks₁<2^P_common (d+2) S:=by
  have h1:=cleared_box_sum_fit d S costs₁ hL₁ hW₁
  have h2:=cleared_box_sum_fit d S costs₂ hL₂ hW₂
  have h3:=covered_count_fit (d+2) S marks₁ (by omega) hm₁
  have h4:=covered_count_fit (d+2) S marks₂ (by omega) hm₂
  exact ⟨product_fit _ _ _ _ h1 h4,product_fit _ _ _ _ h2 h3⟩

end SharpSparseBases.Algorithm.Binary.RawArithmeticBudget

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArithmeticBudget
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
open RawSmallSource RawAuxiliarySource Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem encoded_source_common (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hoNodup:∀i,(order i).Nodup)
    (hR:R≤N) (hZcard:∀i,Fintype.card (Z i)≤N) (hN:2≤N) (hC:0<C) (hCN:C≤N)
    (hsmall:N≤C^(2*(d+2))) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S0:=RawPadding.compactSize N C sizes qs
    let w:=RawPadding.chooseWidth (P_common (d+2)) N C sizes qs
    let raw:=SparseExpand.encodeBinary w qs
    let S:=RawSmallPrep.size w N C sizes raw
    let bound:=(2*(P_common (d+2) S0+(2*(d+2)+4)*S0+(d+2)+3)+3)*S0
    ∃ z:TapeCfg (RawAuxiliaryReady.Alphabet (d+2)) (RawAuxiliaryReady.Phase (d+2)) RawAuxiliaryReady.Register,
      ∃ t≤RawAuxiliaryReady.bitClock (d+2) bound,∃ stk,
      TrCfg (⟨none,none,stk⟩:RawAuxiliaryReady.Cfg (d+2)) z ∧
      Ticks (TM1.step (tr RawAuxiliaryReady.machine)) t (packedTape S (RawAuxiliaryReady.input w N C sizes raw)) z ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.expand .output)))=Recount.recountWire qs ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.thin .output)))=
        Recount.recountWire (reqs order (ThinScan.sourceRetained inc)) ∧
      (∀ k,stk (.raw (RawSmallPrep.maskSlot k))=(InitialMasks.output sizes C).stk k) ∧
      (∀ k,stk (RawAuxiliaryReady.costSlot k)=
        (AuxiliaryCostState.output sizes w (Algorithm.auxiliaryWeight (d+2) N C)).stk k):=by
  exact RawAuxiliarySource.encoded_source_small (P_common (d+2)) order ho hoNodup hR hZcard hN hC hCN hsmall inc
end SharpSparseBases.Algorithm.Binary.RawArithmeticBudget
