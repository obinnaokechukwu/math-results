module
public import WindowTexActualVirtualRunPrefixSplitMaterial
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Segment the already attained cumulative source interval and the
same current strict child's actual virtual run into original slot
lengths. All intermediate records are the deterministic cuts of
that finite attained run. No later source interval or new child
trajectory is required. In particular the first, current, and
exiting records agree with their actual measured witnesses. -/
theorem texActualMeasuredCumulativeVirtualPrefixSlotsMaterial {k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (cursor m j:Nat) (jPos:0<j)
    (parent first current out:TexActualVirtualRecordMaterial k g)
    (firstRows priorRows currentRows:List (Fin k→Fin g))
    (firstActual:texActualVirtualRun source m cursor parent=some (first,firstRows))
    (priorActual:texActualVirtualRun source (j*m) cursor parent=some (current,priorRows))
    (currentActual:texActualVirtualRun source m (cursor+j*m) current=some (out,currentRows)):
    ∃ states:Nat→TexActualVirtualRecordMaterial k g,
      states 0=parent ∧ states 1=first ∧ states j=current ∧ states (j+1)=out ∧
      ∀ i<j+1,∃ rows,texActualVirtualRun source m (cursor+i*m) (states i)=some (states (i+1),rows) :=by
  have total:texActualVirtualRun source ((j+1)*m) cursor parent=some (out,priorRows++currentRows):=by
    rw [Nat.add_mul,Nat.one_mul]
    exact texActualVirtualRunJoin source (j*m) m cursor parent current out priorRows currentRows priorActual currentActual
  have cuts:∀ i≤j+1,∃ c rows,texActualVirtualRun source (i*m) cursor parent=some (c,rows):=by
    intro i hi
    have len:i*m≤(j+1)*m:=Nat.mul_le_mul_right _ hi
    have joined:i*m+((j+1)*m-i*m)=(j+1)*m:=Nat.add_sub_of_le len
    have split:=texActualVirtualRunSplitMaterial source (i*m) ((j+1)*m-i*m) cursor parent out (priorRows++currentRows) (by rw [joined]; exact total)
    obtain ⟨c,l,_r,prefixRun,_,_⟩:=split
    exact ⟨c,l,prefixRun⟩
  let states:Nat→TexActualVirtualRecordMaterial k g:=fun i=>if hi:i≤j+1 then Classical.choose (cuts i hi) else out
  have nth (i:Nat)(hi:i≤j+1):∃ rows,texActualVirtualRun source (i*m) cursor parent=some (states i,rows):=by
    rw [show states i=Classical.choose (cuts i hi) by unfold states; split <;> first | rfl | omega]
    exact Classical.choose_spec (cuts i hi)
  have unique (i:Nat)(hi:i≤j+1)(x:TexActualVirtualRecordMaterial k g)(rows:List (Fin k→Fin g))
      (h:texActualVirtualRun source (i*m) cursor parent=some (x,rows)):states i=x:=by
    obtain ⟨r,atCut⟩:=nth i hi
    exact congrArg Prod.fst (Option.some.inj (atCut.symm.trans h))
  refine ⟨states,?_,?_,?_,?_,?_⟩
  · exact unique 0 (by omega) parent [] (by simpa only [Nat.zero_mul] using (show texActualVirtualRun source 0 cursor parent=some (parent,[]) from rfl))
  · exact unique 1 (by omega) first firstRows (by simpa only [Nat.one_mul] using firstActual)
  · exact unique j (by omega) current priorRows priorActual
  · exact unique (j+1) (by omega) out (priorRows++currentRows) total
  · intro i hi
    obtain ⟨r,atNext⟩:=nth (i+1) (by omega)
    have h:texActualVirtualRun source (i*m+m) cursor parent=some (states (i+1),r):=by
      rw [show i*m+m=(i+1)*m by rw [Nat.add_mul,Nat.one_mul]]
      exact atNext
    obtain ⟨mid,left,right,pre,post,_⟩:=texActualVirtualRunSplitMaterial source (i*m) m cursor parent (states (i+1)) r h
    have eq:states i=mid:=unique i (by omega) mid left pre
    exact ⟨right,by rw [eq]; exact post⟩

end TwoTapes.Physical.Preparation
