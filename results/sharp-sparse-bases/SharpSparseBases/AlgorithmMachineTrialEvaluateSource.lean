module
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
public import SharpSparseBases.AlgorithmMachineCandidateSource
public import SharpSparseBases.AlgorithmMachineRecountSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TrialEvaluate
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

theorem source_served (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c) :
    servedMask (Recount.sourceRow order t.box) (Bitmap.mask remaining) (Recount.sourceRequests order incidence)=
      Bitmap.mask (newlyServed remaining t) := by
  rw [servedMask,Recount.sourceMarks order ho t.box E incidence hinc,MaskIntersection.mask_inter]
  congr 1
  ext c
  simp [Recount.actualMarks,newlyServed,hmark,and_comm]

theorem source_evaluate_one_tape (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (frac:Recount.Label R N Z→Fraction)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool)
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hnum:(CandidateBuild.sourceRecord order frac remaining t).num<2^w)
    (hC:C<2^w) (hD:WeightScan.commonDen frac<2^w)
    (hden:(CandidateBuild.sourceRecord order frac remaining t).den<2^w) :
    let box:=Recount.sourceRow order t.box
    let residual:=Bitmap.mask remaining
    let requests:=Recount.sourceRequests order incidence
    let D:=WeightScan.commonDen frac
    let weights:=order.map (WeightScan.clearedWeight frac)
    let static:=staticWords w D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights w weights).length
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock w order.length C I W tail.length,
      TrCfg (state none none (initialOwners [] (CandidateBuild.sourceEmission w order frac remaining t tail) static)) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (size w order.length C I W tail.length)
        (state (some (.copy .incidence (.read false))) none (initialOwners box tail static))) z := by
  intro box residual requests D weights static I W
  have ha:=Recount.sourceRequest_valid order ho t.box incidence
  have he:box.length=weights.length:=by simp [box,weights,Recount.sourceRow]
  have hr:requests.length=residual.length:=by simp [requests,residual,Recount.sourceRequests,Bitmap.mask_length]
  have hn:WeightScan.dot box weights<2^w:=hnum
  have hm:residual.length<2^w:=by simpa [residual,Bitmap.mask_length] using hC
  have hs:servedMask box residual requests=Bitmap.mask (newlyServed remaining t):=source_served order ho E incidence hinc remaining t hmark
  have hp:D*MaskCount.ones (servedMask box residual requests)<2^w:=by
    rw [hs,MaskCount.ones_mask]
    exact hden
  obtain ⟨z,n,hn',hrel,hrun⟩:=encoded_evaluate_one_tape w D box tail residual weights requests ha he hr hn hm hD hp
  rw [hs,CandidateBuild.sourceEmission_exact] at hrel
  refine ⟨z,n,?_,hrel,?_⟩
  · simpa [box,residual,Recount.sourceRow,Bitmap.mask_length] using hn'
  · simpa [box,residual,Recount.sourceRow,Bitmap.mask_length] using hrun

end SharpSparseBases.Algorithm.Binary.TrialEvaluate
