module
public import SharpSparseBases.AlgorithmMachineRawSingleton
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSingleton
open Turing StackLinker ConditionalTM2
open SharpSparseBases.Algorithm WeightedGreedy
open ClassGridDenseAxes LocalOdometer
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i)
    (U w:ℕ) (hU:∀i,rad R N b i≤U)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (remaining:Finset (Fin C))
    (costMid:Fin d→ℚ) (costLast:ℚ) (hw:0<w) (hc:C<2^w):
    let r:=rad R N b
    let order:=ClassDense.blockOrder r (labels rz)
    let req:=Recount.sourceRequests order incidence
    let residual:=Bitmap.mask remaining
    let ts:=allSingleTrials (fun i=>List.ofFn (rz i).symm) E remaining costMid costLast
    let out:=TrialList.queueWire (TrialList.sourceBoxes order (ts.map (recountTrial E remaining costMid costLast)))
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
  intro r order req residual ts out
  have ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn r).sum:=by
    intro q hq c href i hi
    have H:=Recount.sourceRequest_valid order (labels_complete rz)
      (⟨∅,fun _=>∅,∅⟩:GridBox R N Z) incidence q hq c href i hi
    simp only [Recount.sourceRow,List.length_map] at H
    change i<(ClassDense.blockOrder (rad R N b) (labels rz)).length at H
    rw [SingletonGenerator.order_length rz] at H
    exact H
  have hres:req.length=residual.length:=by simp [req,residual,Recount.sourceRequests,Bitmap.mask]
  have hcl:residual.length<2^w:=by simpa [residual,Bitmap.mask] using hc
  obtain ⟨n,hn,s,h,hout,hax,hrad,hunit,hstat,hproj,hframe⟩:=
    encoded r hr U w hU (by omega) req residual ha hres hw hcl
  have he:=SingletonSourceOrder.filter_map_single rz E incidence hinc remaining costMid costLast hr
  change ((SingleMaskEnum.allMasks r).filter (fun word=>SingletonPositive.positive word residual req)).reverse=
    TrialList.sourceBoxes order ts at he
  rw [he] at hout hproj
  dsimp only [out]
  rw [SingletonGenerator.sourceBoxes_recount]
  exact ⟨n,hn,s,h,hout,hax,hrad,hunit,hstat,hproj,hframe⟩
end SharpSparseBases.Algorithm.Binary.RawSingleton
