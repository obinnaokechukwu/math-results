module
public import SharpSparseBases.AlgorithmMachineSingletonCanonical
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSingleton
open Turing StackLinker ConditionalTM2
open SharpSparseBases.Algorithm WeightedGreedy RawSmallSource RawAuxiliarySource SingletonSourceOrder
open ClassGridDenseAxes LocalOdometer
variable {d R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_order (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hd:∀i,(order i).Nodup)
    (hpos:∀i,0<axisSizes R N order i)
    (U w:ℕ) (hU:∀i,axisSizes R N order i≤U)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C))
    (costMid:Fin d→ℚ) (costLast:ℚ) (hw:0<w) (hc:C<2^w):
    let r:=ClassRawHandoff.reversed (axisSizes R N order)
    let req:=reqs order incidence
    let residual:=Bitmap.mask remaining
    let ts:=allSingleTrials order E remaining costMid costLast
    let out:=TrialList.queueWire (TrialList.sourceBoxes (GreedyBox.canonicalOrder order) (ts.map (recountTrial E remaining costMid costLast)))
    ∃n≤clock r U w req residual,∃s,
      Ticks (TM2.step machine) n (input r w req residual) ⟨none,some false,s⟩ ∧
      s (queueKey (d+2))=out ∧
      (∀i,s (.raw (.axis i))=List.replicate (r i) true) ∧
      (∀i,s (.raw (.radix i))=List.replicate (r i-1) false) ∧
      s (.raw .unit)=bits w 1 ∧
      (∀f,s (.raw (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req residual f) ∧
      project (genLayout (d+2)) s=(SingletonGenerator.cfg none (some false) (iterate (initialState r) (capacity (initialState r))) [] [] out
         (TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req residual)).stk ∧
      (∀j,(∀k,j≠genSlot k)→s j=seeded r w req residual j):=by
  intro r req residual ts out
  let rz:=rankEquiv order ho hd
  have hr:∀i,0<rad R N (fun i=>(order i).length) i:=by
    rw [←canonical_rad order];intro i;exact hpos i.rev
  have hU':∀i,rad R N (fun i=>(order i).length) i≤U:=by
    rw [←canonical_rad order];intro i;exact hU i.rev
  have H:=encoded_source rz hr U w hU' E incidence hinc remaining costMid costLast hw hc
  dsimp only at H
  change _ at H
  have hO:(fun i=>List.ofFn (rz i).symm)=order:=rank_order order ho hd
  have hL:ClassDense.blockOrder (rad R N (fun i=>(order i).length)) (ClassGridDenseAxes.labels rz)=
      GreedyBox.canonicalOrder (R:=R) (N:=N) order:=canonical_labels order ho hd
  rw [hO,hL,←canonical_rad order] at H
  exact H
end SharpSparseBases.Algorithm.Binary.RawSingleton
