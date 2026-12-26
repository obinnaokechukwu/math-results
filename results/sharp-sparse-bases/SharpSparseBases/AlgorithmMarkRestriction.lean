module
public import SharpSparseBases.AlgorithmPadding
public import SharpSparseBases.AlgorithmTrialDomains
import all SharpSparseBases.WeightedGridBridge
import all SharpSparseBases.AlgorithmWeightedCandidate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedMarked WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,DecidableEq (Z i)]
  {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}

theorem gridMarks_active (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (G:RetainedGrid F g) (x:Fin R) (y:Fin N) :
    gridMarks (restrictRemaining E remaining) G x y⊆remaining := by
  classical
  intro c hc
  have he := (Finset.mem_filter.mp hc).2
  obtain ⟨p,hp,_⟩:=Finset.mem_image.mp he
  have hz: (x,gridValue g p.1,p.2)∈restrictRemaining E remaining c:=(Finset.mem_filter.mp hp).2
  by_contra hn
  simp [restrictRemaining,hn] at hz

theorem gridMarks_active_exact (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (G:RetainedGrid F g) (x:Fin R) (y:Fin N) :
    restrictMarkset (gridMarks (restrictRemaining E remaining) G x y) remaining=
      retainedRowMarks (fun c:↥remaining=>E c.val) G x y := by
  classical
  ext c
  simp [restrictMarkset,gridMarks,retainedRowMarks,GridMarkedColumns,markedRowSites,restrictRemaining]

theorem gridMarks_active_size (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (G:RetainedGrid F g) (x:Fin R) (y:Fin N) :
    (gridMarks (restrictRemaining E remaining) G x y).card=
      (retainedRowMarks (fun c:↥remaining=>E c.val) G x y).card := by
  rw [←gridMarks_active_exact,restrictMarkset_card _ _ (gridMarks_active E remaining G x y)]

end SharpSparseBases.Algorithm
