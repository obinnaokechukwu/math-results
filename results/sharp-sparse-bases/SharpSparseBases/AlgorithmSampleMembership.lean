module
public import SharpSparseBases.AlgorithmSampleTrials
public import SharpSparseBases.AlgorithmTrialDomains
import all SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem sampledLengthsTrial_mem (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A v:ℕ) (remaining:Finset (Fin C)) (b:Fin d→ℕ)
    (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (l k t:ℕ) (hl:1≤l ∧ l≤remaining.card) (hk:2≤k ∧ k≤min l remaining.card)
    (ht:1≤t ∧ t≤2*(2^v)*k)
    (trial:Trial (Fin C) (GridBox R N Z))
    (hc:
      let r:=remaining.card
      let E':=restrictRemaining E remaining
      let F:=dyadicClass E' v
      let mult:=2^v
      let P:=32*A*(v+1)^2
      let T:=r*∏i,b i
      let T0:=T/(mult*P)
      let a:=8*(d+2)
      let B:ℚ:=((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
      let g:=gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
        (fullGridSeed (fun i _=>seed i)) a B ((R:ℚ)*T)
      let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
      let G:=trimGrid S (siteOrder b N) T0
      F.Nonempty ∧ 0<T0 ∧ (goodRows S T0).Nonempty ∧
        checkedCandidate E' G hN l mult k t costMid costLast=some trial) :
    trial∈sampledLengthsTrial order horder seed E globalN A v remaining b hN costMid costLast := by
  classical
  dsimp only at hc
  obtain ⟨hF,hT0,hrows,htrial⟩:=hc
  unfold sampledLengthsTrial
  dsimp only
  rw [ite_eq_right (not_or.mpr ⟨hF.ne_empty,hT0.ne'⟩),ite_eq_right hrows.ne_empty]
  apply List.mem_flatMap.mpr
  refine ⟨l-1,List.mem_range.mpr (by omega),?_⟩
  have hl':l-1+1=l:=by omega
  rw [hl']
  apply List.mem_flatMap.mpr
  refine ⟨k-2,List.mem_range.mpr (by omega),?_⟩
  have hk':k-2+2=k:=by omega
  rw [hk']
  apply List.mem_filterMap.mpr
  refine ⟨t-1,List.mem_range.mpr (by omega),?_⟩
  rw [show t-1+1=t by omega]
  exact htrial

theorem allSampleTrials_mem (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A v:ℕ) (remaining:Finset (Fin C)) (b:Fin d→ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hv:v≤remaining.card)
    (hb:∀i,1≤b i ∧ b i≤remaining.card) (trial:Trial (Fin C) (GridBox R N Z))
    (ht:trial∈sampledLengthsTrial order horder seed E globalN A v remaining b hN costMid costLast) :
    trial∈allSampleTrials order horder seed E globalN A remaining hN costMid costLast := by
  exact List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b,lengthOrders_complete d remaining.card b hb,ht⟩⟩

end SharpSparseBases.Algorithm
