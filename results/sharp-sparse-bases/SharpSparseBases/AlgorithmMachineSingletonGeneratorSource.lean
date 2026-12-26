module
public import SharpSparseBases.AlgorithmMachineSingletonGenerator
public import SharpSparseBases.AlgorithmCandidateUnion
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingletonGenerator
open Turing ConditionalTM2
open SharpSparseBases.Algorithm WeightedGreedy
open ClassGridDenseAxes LocalOdometer
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem order_length (rz:∀i,Z i≃Fin (b i)):
    (ClassDense.blockOrder (rad R N b) (labels rz)).length=(List.ofFn (rad R N b)).sum:=by
  unfold ClassDense.blockOrder
  rw [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn]
  congr 1
  congr 1
  funext i; simp

omit [∀i,Fintype (Z i)] in
theorem sourceBoxes_recount (order:List (Recount.Label R N Z))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (ts:List (Trial (Fin C) (GridBox R N Z))):
    TrialList.sourceBoxes order (ts.map (recountTrial E remaining costMid costLast))=
      TrialList.sourceBoxes order ts:=by
  simp [TrialList.sourceBoxes,←List.map_reverse,List.map_map,Function.comp_def,recountTrial]

theorem encoded_source (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i)
    (U w:ℕ) (hU:∀i,rad R N b i≤U)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C))
    (costMid:Fin d→ℚ) (costLast:ℚ) (hw:0<w) (hc:C<2^w):
    let r:=rad R N b
    let order:=ClassDense.blockOrder r (labels rz)
    let L:=order.length
    let req:=Recount.sourceRequests order incidence
    let residual:=Bitmap.mask remaining
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights L) req residual
    let ts:=allSingleTrials (fun i=>List.ofFn (rz i).symm) E remaining costMid costLast
    ∃n≤clock (d+2) U L (capacity (initialState r)) w req residual,
      Ticks (TM2.step machine) n
      (cfg (some (.gen (.mask (CellMask.firstPhase (d+2))))) none (initialState r) [false] [false] [false] static)
      (cfg none (some false) (iterate (initialState r) (capacity (initialState r))) [] []
        (TrialList.queueWire (TrialList.sourceBoxes order
          (ts.map (recountTrial E remaining costMid costLast)))) static):=by
  intro r order L req residual static ts
  have ha:∀q∈req,∀c∈q,∀i∈c,i<L:=by
    intro q hq c href i hi
    have H:=Recount.sourceRequest_valid order (labels_complete rz)
      (⟨∅,fun _=>∅,∅⟩:GridBox R N Z) incidence q hq c href i hi
    simpa [L,Recount.sourceRow] using H
  have hres:req.length=residual.length:=by simp [req,residual,Recount.sourceRequests,Bitmap.mask]
  have hcl:residual.length<2^w:=by simpa [residual,Bitmap.mask] using hc
  have hl:∀box∈SingleMaskEnum.allMasks r,box.length=L:=by
    intro box hb
    exact (ClassDense.allMasks_length r hr box hb).trans (order_length rz).symm
  obtain ⟨n,hn,h⟩:=encoded r hr U w L hU (by omega) residual req ha hres hw hcl hl
  have he:=SingletonSourceOrder.filter_map_single rz E incidence hinc remaining costMid costLast hr
  change ((SingleMaskEnum.allMasks r).filter (fun word=>SingletonPositive.positive word residual req)).reverse=
    TrialList.sourceBoxes order ts at he
  rw [he] at h
  rw [sourceBoxes_recount]
  exact ⟨n,hn,h⟩
end SharpSparseBases.Algorithm.Binary.SingletonGenerator
