module
public import SharpSparseBases.AlgorithmDetCandidate
public import SharpSparseBases.AlgorithmSourceMoment
public import SharpSparseBases.AlgorithmMarkRestriction
import all SharpSparseBases.WeightedGridBridge
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedMarked WeightedGreedy WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

omit [∀i,Fintype (Z i)] in
set_option maxHeartbeats 800000 in
theorem checkedCandidate_source_ordinary (P:Parameters d) (ε:ℝ) (n:ℕ)
    (hε:0<ε) {R0:ℕ→ℝ} (he:P.OrdinaryEnvelope R0 ε n)
    (hRN:0<R0 n) (hP:0<P.loss n) (hN:0<N) (hNval:(N:ℝ)=P.N n)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (hr:(remaining.card:ℝ)=P.r n) (hr0:0<remaining.card)
    (hL:PartialGridLatin (fun c:↥remaining=>E c.val))
    {F:Finset (GridCell (Fin R) (Fin N) Z)}
    (hclass:F⊆dyadicClass (fun c:↥remaining=>E c.val) (P.v n))
    {g:GridDraw Z (fun i=>P.b i.castSucc n)}
    (G:RetainedGrid F g) (S:Finset (Fin R))
    (hS:R0 n≤(S.card:ℝ))
    (htrim:∀x∈S,(GridRowColumns G x).card=P.T0 n)
    (hout:∀x,x∉S→GridRowColumns G x=∅)
    (Bad:↥S→Finset ↥S) (hbad:∀x,(Bad x).card≤P.exceptional ε n+1)
    (hinter:∀x y,y∉Bad x→((GridRowColumns G x.val∩GridRowColumns G y.val).card:ℝ)≤P.T0 n*P.delta ε n)
    (t:ℕ) (hε0:ε/2≤1-(t:ℝ)/(((2^P.v n:ℕ):ℝ)*(P.k ε n:ℝ)))
    (hε1:1-(t:ℝ)/(((2^P.v n:ℕ):ℝ)*(P.k ε n:ℝ))≤ε)
    (ht:0<t)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm0:∀i,0≤costMid i) (hl0:0≤costLast) :
    ∃ trial:Trial (Fin C) (GridBox R N Z),
      checkedCandidate (restrictRemaining E remaining) G hN (P.b (Fin.last d) n)
        (2^P.v n) (P.k ε n) t costMid costLast=some trial ∧
      trial.marks.Nonempty ∧
      ε^2*P.r n/(128*(P.loss n)^2)≤trial.marks.card ∧
      (trial.box.rows.card:ℝ)*((1-ε)*P.g n*(P.k ε n:ℝ))≤trial.marks.card ∧
      (trial.cost:ℝ)≤trial.box.rows.card+∑i,(costMid i:ℝ)*P.b i.castSucc n+(costLast:ℝ)*P.b (Fin.last d) n := by
  classical
  let r:=remaining.card
  let mult:ℕ:=2^P.v n
  let k:=P.k ε n
  let T:=P.T0 n
  let ell:ℕ:=∏i:Fin d,P.b i.castSucc n
  let E':=restrictRemaining E remaining
  let M:=gridMarks E' G
  have hF:F⊆MarkedCells (fun c:↥remaining=>E c.val):=hclass.trans (Finset.filter_subset _ _)
  have hF' : F⊆dyadicClass E' (P.v n) := by unfold E'; rw [restrictClass_exact];exact hclass
  have hL' : PartialGridLatin E' := by
    constructor
    · intro c x z y y' hy hy'
      by_cases hc:c∈remaining
      · exact hL.last_unique ⟨c,hc⟩ x z y y'
          (by simpa [E',restrictRemaining,hc] using hy)
          (by simpa [E',restrictRemaining,hc] using hy')
      · simp [E',restrictRemaining,hc] at hy
    · intro c x x' z y hy hy'
      by_cases hc:c∈remaining
      · exact hL.row_unique ⟨c,hc⟩ x x' z y
          (by simpa [E',restrictRemaining,hc] using hy)
          (by simpa [E',restrictRemaining,hc] using hy')
      · simp [E',restrictRemaining,hc] at hy
    · intro c x y z z' i hy hy' hj
      by_cases hc:c∈remaining
      · exact hL.middle_unique ⟨c,hc⟩ x y z z' i
          (by simpa [E',restrictRemaining,hc] using hy)
          (by simpa [E',restrictRemaining,hc] using hy') hj
      · simp [E',restrictRemaining,hc] at hy
  have hrc:(Fintype.card (↥remaining):ℝ)=P.r n := by simpa using hr
  have hS0:0<S.card := by exact_mod_cast hRN.trans_le hS
  have hell:(ell:ℝ)=P.ell n := by unfold ell;rw [Nat.cast_prod];rfl
  have hmult:(mult:ℝ)=P.g n := by unfold mult Parameters.g;push_cast;rfl
  have he' := he
  obtain ⟨hk,hkb,hT,he0,_,_,hpen,hcov⟩:=he'
  have heNat:0<ell := by exact_mod_cast (hell ▸ he0)
  have hpen' : (k.choose 2:ℝ)*(2*mult*ell:ℕ)/T≤1/2 := by
    push_cast;rw [hmult,hell];simpa [mul_assoc] using hpen
  have hm := P.actual_ordinary_grid_moment ε n he hRN hN hNval hL hF G S hrc hS hclass htrim Bad hbad hinter
  have hmoment:∀c:↥remaining,
      average (fun Y:WeightedMarked.Sample N (P.b (Fin.last d) n)=>(WeightedGreedy.Z k
        (fun x:↥S=>GridRowColumns G x.val)
        (fun x y=>restrictMarkset (M x.val y) remaining) Y c)^2)≤
        2*((S.card:ℝ)*nuStar N (P.b (Fin.last d) n) k T ell)^2 := by
    intro c
    simpa only [M,E',gridMarks_active_exact] using hm c
  have hMR:∀x y,M x y⊆remaining:=gridMarks_active E remaining G
  have hLfull := retainedRowMarks_degrees hL' (hF'.trans (Finset.filter_subset _ _)) G
      (Finset.univ:Finset (Fin R)) (P.v n) hF'
  have hMcard:∀x y,y∈GridRowColumns G x→mult≤(M x y).card ∧ (M x y).card≤2*mult := by
    intro x y hy
    exact hLfull.1 ⟨x,Finset.mem_univ _⟩ y hy
  have hMdeg:∀x c,(markColumns (GridRowColumns G x) (M x) c).card≤ell := by
    intro x c
    exact hLfull.2.1 ⟨x,Finset.mem_univ _⟩ c
  have hmk:0<mult*k:=by positivity
  have ht0 : ε/2≤1-(t:ℝ)/(mult*k:ℝ):=hε0
  have ht1 : 1-(t:ℝ)/(mult*k:ℝ)≤ε:=hε1
  have hε0' :0<1-(t:ℚ)/(mult*k:ℚ) := by
    exact_mod_cast (show 0<((1-(t:ℚ)/(mult*k:ℚ):ℚ):ℝ) by
      push_cast
      exact (by linarith : 0<ε/2).trans_le ht0)
  have hε1' :1-(t:ℚ)/(mult*k:ℚ)<1 := by
    have ht' : 0<(t:ℚ):=by exact_mod_cast ht
    have hm' : 0<(mult:ℚ)*k:=by positivity
    linarith [div_pos ht' hm']
  obtain ⟨trial,htrial,hpos,hcard,hrow,hcost⟩:=checkedCandidate_of_moments E' G hN
    (P.b (Fin.last d) n) mult k t T hk hkb hT (by positivity) heNat S remaining hS0 hr0 htrim hout
    hMR hMcard hMdeg hε0' hε1' hpen' hmoment costMid costLast hm0 hl0
  refine ⟨trial,htrial,hpos,?_,?_,hcost⟩
  · have hsigma:P.r n/(2*P.loss n)≤(mult:ℝ)*T/ell:=by
      unfold sigma at hcov
      rw [hmult,hell]
      convert hcov using 1;ring
    have hp:0<P.r n:=by rw [←hr];positivity
    refine le_trans ?_ hcard
    calc
      _ = (ε/2)^2*(P.r n/(2*P.loss n))^2/(8*(r:ℝ)) := by
        unfold r;rw [hr];field_simp [hp.ne',hP.ne'];ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht0 2)
          (pow_le_pow_left₀ (by positivity) hsigma 2) (sq_nonneg _) (sq_nonneg _)
  · refine le_trans ?_ hrow
    rw [←hmult]
    gcongr

end SharpSparseBases.Algorithm
