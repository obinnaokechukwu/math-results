module
public import SharpSparseBases.AlgorithmDetLast
public import SharpSparseBases.AlgorithmSampleTrials
import all SharpSparseBases.AlgorithmWeightedCandidate
import all SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedMarked WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
  {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}

omit [∀i,Fintype (Z i)] in
theorem checkedCandidate_of_moments
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g)
    (hN:0<N) (l mult k t T:ℕ) (hk:2≤k) (hkl:k≤l) (hT:0<T)
    (hmult:0<mult) (hell:0<∏i,b i)
    (rowsLive:Finset (Fin R)) (marksLive:Finset (Fin C))
    (hR:0<rowsLive.card) (hC:0<marksLive.card)
    (hcard:∀x∈rowsLive,(GridRowColumns G x).card=T)
    (hout:∀x,x∉rowsLive→GridRowColumns G x=∅)
    (hmark:∀x y,gridMarks E G x y⊆marksLive)
    (hm:∀x y,y∈GridRowColumns G x→mult≤(gridMarks E G x y).card ∧ (gridMarks E G x y).card≤2*mult)
    (hdeg:∀x c,(markColumns (GridRowColumns G x) (gridMarks E G x) c).card≤∏i,b i)
    (hε0:0<1-(t:ℚ)/(mult*k:ℚ)) (hε1:1-(t:ℚ)/(mult*k:ℚ)<1)
    (hpen:(k.choose 2:ℝ)*(2*mult*(∏i,b i):ℕ)/T≤1/2)
    (hmoment:∀c:↥marksLive,
      average (fun Y:WeightedMarked.Sample N l=>(WeightedGreedy.Z k
        (fun x:↥rowsLive=>GridRowColumns G x.val)
        (fun x y=>restrictMarkset (gridMarks E G x.val y) marksLive) Y c)^2)≤
        2*((rowsLive.card:ℝ)*nuStar N l k T (∏i,b i))^2)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hmid:∀i,0≤costMid i) (hlast:0≤costLast) :
    ∃ trial:Trial (Fin C) (GridBox R N Z),
      checkedCandidate E G hN l mult k t costMid costLast=some trial ∧
      trial.marks.Nonempty ∧
      ((1-(t:ℝ)/(mult*k:ℝ))^2*((mult:ℝ)*T/(∏i,b i:ℕ))^2/(8*(marksLive.card:ℝ)))≤trial.marks.card ∧
      (trial.box.rows.card:ℝ)*((1-(1-(t:ℝ)/(mult*k:ℝ)))*(mult:ℝ)*k)≤trial.marks.card ∧
      (trial.cost:ℝ)≤trial.box.rows.card+∑i,(costMid i:ℝ)*b i+(costLast:ℝ)*l := by
  classical
  let ε:ℚ:=1-(t:ℚ)/(mult*k:ℚ)
  obtain ⟨hJ,hK,Y,rows,ho,hpos,hrows,hcov⟩ :=
    deterministic_last_score hN hk hkl hT hmult hell rowsLive marksLive hR hC
      (GridRowColumns G) (gridMarks E G) hcard hout hmark hm hdeg ε hε0 hε1 hpen hmoment
  let box:=sampleBox g Y rows
  let trial:Trial (Fin C) (GridBox R N Z):=
    ⟨box,coveredRows (fun x=>rowCover (GridRowColumns G x) (gridMarks E G x) Y) rows,
      gridBoxCost costMid costLast box⟩
  have hcast : (ε:ℝ)=1-(t:ℝ)/(mult*k:ℝ) := by unfold ε;push_cast;rfl
  refine ⟨trial,?_,Finset.card_pos.mp hpos,?_,?_,?_⟩
  · simp [checkedCandidate,hJ,hK,sampledCandidate,ε,ho,trial,box]
  · simpa [trial,hcast] using hcov
  · simpa [trial,box,sampleBox,hcast] using hrows
  · unfold trial gridBoxCost box sampleBox
    push_cast
    apply add_le_add
    · apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hmid i)
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hlast)
      exact_mod_cast (Finset.card_image_le.trans (by simp))

end SharpSparseBases.Algorithm
