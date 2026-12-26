module
public import SharpSparseBases.AlgorithmMachineRound
public import SharpSparseBases.AlgorithmMachineRecountSource
public import SharpSparseBases.AlgorithmSourceLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Round
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def candidateRecord (order:List (Recount.Label R N Z)) (remaining:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (t:Trial (Fin C) (GridBox R N Z)):BestScan.Record :=
  ⟨(fraction t).numerator.toNat,(fraction t).denominator,
    payload (Recount.sourceRow order t.box) (Bitmap.mask (newlyServed remaining t))⟩

theorem candidate_value (order:List (Recount.Label R N Z)) (remaining:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (t:Trial (Fin C) (GridBox R N Z))
    (h:0≤(fraction t).numerator) (hv:(fraction t).value=ratio remaining t) :
    BestScan.value (candidateRecord order remaining fraction t)=ratio remaining t := by
  rw [←hv,TrialBest.fraction_value_nat _ h]
  rfl

theorem rowUnion (order:List (Recount.Label R N Z)) (a b:GridBox R N Z) :
    List.zipWith (Bitmap.bitOp .union) (Recount.sourceRow order a) (Recount.sourceRow order b)
      =Recount.sourceRow order (unionGridBox a b) := by
  induction order with
  | nil=>rfl
  | cons l ls ih=>
    simp only [Recount.sourceRow,List.map_cons,List.zipWith_cons_cons] at *
    rw [ih]
    congr 1
    cases l with
    | inl x=>simp [Bitmap.bitOp,Recount.labelHit,unionGridBox,Finset.mem_union]
    | inr l=>cases l with
      | inl l=>rcases l with ⟨i,z⟩;simp [Bitmap.bitOp,Recount.labelHit,unionGridBox,Finset.mem_union]
      | inr y=>simp [Bitmap.bitOp,Recount.labelHit,unionGridBox,Finset.mem_union]

theorem candidate_payload_length (order:List (Recount.Label R N Z)) (remaining:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (t:Trial (Fin C) (GridBox R N Z)) :
    (candidateRecord order remaining fraction t).payload.length=2*order.length+2*C+2 := by
  simp [candidateRecord,payload,FieldParse.wire,Recount.sourceRow,Bitmap.mask_length];omega

theorem source_round_one_tape
    (order:List (Recount.Label R N Z)) (u:ℕ) (current:GridBox R N Z)
    (remaining:Finset (Fin C)) (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (ts:List (Trial (Fin C) (GridBox R N Z))) (a:Trial (Fin C) (GridBox R N Z))
    (bs:List (Trial (Fin C) (GridBox R N Z)))
    (hfilter:ts.filter (fun t=>decide (0<(newlyServed remaining t).card))=a::bs)
    (hval:∀t∈a::bs,0≤(fraction t).numerator ∧ (fraction t).value=ratio remaining t)
    (hfit:∀t∈a::bs,(fraction t).numerator.toNat<2^u ∧ (fraction t).denominator<2^u) :
    let f:=candidateRecord order remaining fraction
    let M:=2*order.length+2*C+2
    let inputRow:=Recount.sourceRow order current
    let req:=Bitmap.mask remaining
    ∃ best, bestTrial remaining ts=some best ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock u M bs.length order.length C,
        TrCfg (state none none (owners (finalScan (2*u+1) (f best) []) [] [] [] []
          (Recount.sourceRow order (unionGridBox current best.box)) (Bitmap.mask (remaining\newlyServed remaining best)))) z ∧
        Ticks (TM1.step (tr machine)) n (packedTape (inputSize u M bs.length order.length C)
          (input u (f a) (bs.map f) inputRow req)) z := by
  intro f M inputRow req
  have hgood:∀t∈a::bs,BestScan.Good u M (f t):=by
    intro t ht
    exact ⟨(hfit t ht).1,(fraction t).positive,(hfit t ht).2,(candidate_payload_length order remaining fraction t).le⟩
  have ha:=hgood a (by simp)
  have hg:∀b∈bs.map f,BestScan.Good u M b:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    exact hgood t (by simp [ht])
  obtain ⟨best,hbest⟩:=argmax_some (fun t=>-ratio remaining t) (xs:=a::bs) (by simp)
  have hsource:bestTrial remaining ts=some best:=by rw [bestTrial,hfilter,hbest]
  have he:=BestScan.argmax_map_value f (ratio remaining) (a::bs)
    (fun t ht=>candidate_value order remaining fraction t (hval t ht).1 (hval t ht).2)
  rw [hbest] at he
  simp only [List.map_cons,Option.map_some] at he
  rw [BestScan.fold_argmax (f a) (bs.map f) ha.2.1 (fun b hb=>(hg b hb).2.1)] at he
  have he':(bs.map f).foldl BestScan.pick (f a)=f best:=Option.some.inj he
  have hsel:((bs.map f).foldl BestScan.pick (f a)).payload=
      payload (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)):=by rw [he'];rfl
  have hb:inputRow.length=(Recount.sourceRow order best.box).length:=by simp [inputRow,Recount.sourceRow]
  have hm:req.length=(Bitmap.mask (newlyServed remaining best)).length:=by simp [req,Bitmap.mask_length]
  obtain ⟨z,n,hn,hrel,hrun⟩:=encoded_round_one_tape u M (f a) (bs.map f) inputRow req
    (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)) ha hg hsel hb hm
  rw [he',rowUnion,show req=Bitmap.mask remaining from rfl,Bitmap.mask_remove] at hrel
  refine ⟨best,hsource,z,n,?_,hrel,?_⟩
  · simpa [inputRow,req,Recount.sourceRow,Bitmap.mask_length] using hn
  · simpa [inputRow,req,Recount.sourceRow,Bitmap.mask_length] using hrun

end SharpSparseBases.Algorithm.Binary.Round
