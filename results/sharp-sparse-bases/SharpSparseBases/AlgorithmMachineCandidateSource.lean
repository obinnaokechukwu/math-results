module
public import SharpSparseBases.AlgorithmMachineCandidateBuild
public import SharpSparseBases.AlgorithmMachineWeightSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CandidateBuild
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open scoped BigOperators

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

def sourceRecord (order:List (Recount.Label R N Z))
    (frac:Recount.Label R N Z→Fraction) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)):BestScan.Record :=
  ⟨WeightScan.clearedDot order t.box (WeightScan.clearedWeight frac),
    WeightScan.commonDen frac*(newlyServed remaining t).card,
    Round.payload (Recount.sourceRow order t.box) (Bitmap.mask (newlyServed remaining t))⟩

theorem sourceRecord_value (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hn:order.Nodup)
    (frac:Recount.Label R N Z→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hnum:∀q,0≤(frac q).numerator) (hval:∀q,(frac q).value=WeightScan.labelCost costMid costLast q)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hpos:0<(newlyServed remaining t).card) (hcost:t.cost=gridBoxCost costMid costLast t.box) :
    BestScan.value (sourceRecord order frac remaining t)=ratio remaining t := by
  obtain ⟨hD,hw⟩:=WeightScan.actual_cleared_table frac costMid costLast hnum hval
  have he:=WeightScan.sourceFraction_exact order ho hn (WeightScan.clearedWeight frac) (WeightScan.commonDen frac) hD
    costMid costLast hw remaining t hpos hcost
  simpa [BestScan.value,sourceRecord,WeightScan.sourceFraction,Fraction.value] using he

def sourceEmission (w:ℕ) (order:List (Recount.Label R N Z))
    (frac:Recount.Label R N Z→Fraction) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool):List Bool :=
  if 0<(newlyServed remaining t).card then true::(BestLoad.wire w (sourceRecord order frac remaining t)++tail) else tail

theorem sourceEmission_exact (w:ℕ) (order:List (Recount.Label R N Z))
    (frac:Recount.Label R N Z→Fraction) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool) :
    emitted w (WeightScan.commonDen frac) (Recount.sourceRow order t.box)
      (Bitmap.mask (newlyServed remaining t)) tail (order.map (WeightScan.clearedWeight frac))=
      sourceEmission w order frac remaining t tail := by
  simp [emitted,sourceEmission,sourceRecord,MaskCount.ones_mask,WeightScan.clearedDot]

theorem source_candidate_one_tape (w:ℕ) (order:List (Recount.Label R N Z))
    (frac:Recount.Label R N Z→Fraction) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool)
    (hnum:(sourceRecord order frac remaining t).num<2^w)
    (hC:C<2^w) (hD:WeightScan.commonDen frac<2^w)
    (hden:(sourceRecord order frac remaining t).den<2^w) :
    let box:=Recount.sourceRow order t.box
    let marks:=Bitmap.mask (newlyServed remaining t)
    let D:=WeightScan.commonDen frac
    let weights:=order.map (WeightScan.clearedWeight frac)
    ∃ z:TapeCfg Alphabet Phase Register,∃n≤ordinaryClock w order.length C tail.length,
      TrCfg (cfg none none [] [] [] [] [] [] [] [] (sourceEmission w order frac remaining t tail)) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputSize w order.length C tail.length)
        (cfg (some (.weight .next)) none box marks (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)) z := by
  intro box marks D weights
  have he:box.length=weights.length:=by simp [box,weights,Recount.sourceRow]
  have hn:WeightScan.dot box weights<2^w:=hnum
  have hm:marks.length<2^w:=by simpa [marks,Bitmap.mask_length] using hC
  have hp:D*MaskCount.ones marks<2^w:=by simpa [marks,MaskCount.ones_mask,D,sourceRecord] using hden
  obtain ⟨z,n,hn',hrel,hrun⟩:=encoded_candidate_one_tape w D box marks tail weights he hn hm hD hp
  rw [sourceEmission_exact] at hrel
  exact ⟨z,n,by simpa [box,marks,Bitmap.mask_length,Recount.sourceRow] using hn',hrel,
    by simpa [box,marks,Bitmap.mask_length,Recount.sourceRow] using hrun⟩

end SharpSparseBases.Algorithm.Binary.CandidateBuild
