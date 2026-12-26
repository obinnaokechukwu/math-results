module
public import SharpSparseBases.AlgorithmMachineTrialList
public import SharpSparseBases.AlgorithmMachineTrialEvaluateSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TrialList
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

def sourceBoxes (order:List (Recount.Label R N Z))
    (ts:List (Trial (Fin C) (GridBox R N Z))):List (List Bool) :=
  ts.reverse.map (fun t=>Recount.sourceRow order t.box)

def sourceRecords (order:List (Recount.Label R N Z)) (frac:Recount.Label R N Z→Fraction)
    (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z))):List BestScan.Record :=
  (ts.filter fun t=>decide (0<(newlyServed remaining t).card)).map
    (CandidateBuild.sourceRecord order frac remaining)

theorem sourceValid (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (frac:Recount.Label R N Z→Fraction)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hnum:(CandidateBuild.sourceRecord order frac remaining t).num<2^w)
    (hC:C<2^w) (hD:WeightScan.commonDen frac<2^w)
    (hden:(CandidateBuild.sourceRecord order frac remaining t).den<2^w) :
    Valid w (WeightScan.commonDen frac) (Recount.sourceRow order t.box) (Bitmap.mask remaining)
      (order.map (WeightScan.clearedWeight frac)) (Recount.sourceRequests order incidence) := by
  refine ⟨Recount.sourceRequest_valid order ho t.box incidence,?_,?_,hnum,?_,hD,?_⟩
  · simp [Recount.sourceRow]
  · simp [Recount.sourceRequests,Bitmap.mask_length]
  · simpa [Bitmap.mask_length] using hC
  · rw [TrialEvaluate.source_served order ho E incidence hinc remaining t hmark,MaskCount.ones_mask]
    exact hden

theorem sourceEmission (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (frac:Recount.Label R N Z→Fraction)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool)
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c) :
    emission w (WeightScan.commonDen frac) (Recount.sourceRow order t.box) (Bitmap.mask remaining) tail
      (order.map (WeightScan.clearedWeight frac)) (Recount.sourceRequests order incidence)=
      CandidateBuild.sourceEmission w order frac remaining t tail := by
  rw [emission,TrialEvaluate.source_served order ho E incidence hinc remaining t hmark,CandidateBuild.sourceEmission_exact]

theorem sourceStream (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (frac:Recount.Label R N Z→Fraction)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c) :
    finalStream w (WeightScan.commonDen frac) (sourceBoxes order ts) (Bitmap.mask remaining) [false]
      (order.map (WeightScan.clearedWeight frac)) (Recount.sourceRequests order incidence)=
      BestScan.recordsWire w (sourceRecords order frac remaining ts) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have htail:=ih (fun r hr=>hmark r (by simp [hr]))
    unfold finalStream sourceBoxes
    rw [List.reverse_cons,List.map_append,List.foldl_append]
    change emission w (WeightScan.commonDen frac) (Recount.sourceRow order t.box) (Bitmap.mask remaining)
       (finalStream w (WeightScan.commonDen frac) (sourceBoxes order ts) (Bitmap.mask remaining) [false]
         (order.map (WeightScan.clearedWeight frac)) (Recount.sourceRequests order incidence))
         (order.map (WeightScan.clearedWeight frac)) (Recount.sourceRequests order incidence)=_
    rw [htail,sourceEmission w order ho frac E incidence hinc remaining t _ (hmark t (by simp))]
    by_cases hp:0<(newlyServed remaining t).card
    · simp only [CandidateBuild.sourceEmission,hp,ite_eq_left,sourceRecords,List.filter_cons,decide_eq_true_eq,List.map_cons,BestScan.recordsWire]
      rfl
    · simp only [CandidateBuild.sourceEmission,hp,sourceRecords,List.filter_cons,decide_eq_true_eq]
      simp

theorem source_list_one_tape (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (frac:Recount.Label R N Z→Fraction)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hnum:∀t∈ts,(CandidateBuild.sourceRecord order frac remaining t).num<2^w)
    (hC:C<2^w) (hD:WeightScan.commonDen frac<2^w)
    (hden:∀t∈ts,(CandidateBuild.sourceRecord order frac remaining t).den<2^w) :
    let boxes:=sourceBoxes order ts
    let residual:=Bitmap.mask remaining
    let requests:=Recount.sourceRequests order incidence
    let D:=WeightScan.commonDen frac
    let weights:=order.map (WeightScan.clearedWeight frac)
    let static:=TrialEvaluate.staticWords w D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights w weights).length
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock w order.length C I W ts.length 1,
      TrCfg (cfg none (some false) [] (BestScan.recordsWire w (sourceRecords order frac remaining ts)) static []) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (size w order.length C I W ts.length 1)
        (cfg (some .next) none [] [false] static (queueWire boxes))) z := by
  intro boxes residual requests D weights static I W
  have hr:requests.length=residual.length:=by simp [requests,residual,Recount.sourceRequests,Bitmap.mask_length]
  have hv:∀b∈boxes,Valid w D b residual weights requests:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    have ht':t∈ts:=List.mem_reverse.mp ht
    exact sourceValid w order ho frac E incidence hinc remaining t (hmark t ht') (hnum t ht') hC hD (hden t ht')
  obtain ⟨z,n,hn,hrel,hrun⟩:=encoded_list_one_tape w D boxes [false] residual weights requests hr hv
  rw [sourceStream w order ho frac E incidence hinc remaining ts hmark] at hrel
  refine ⟨z,n,?_,hrel,?_⟩
  · simpa [boxes,residual,weights,sourceBoxes,Bitmap.mask_length] using hn
  · simpa [boxes,residual,weights,sourceBoxes,Bitmap.mask_length] using hrun

end SharpSparseBases.Algorithm.Binary.TrialList
