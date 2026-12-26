module
public import SharpSparseBases.AlgorithmMachineDynamicRoundSource
public import SharpSparseBases.AlgorithmMachineRawRationalWeightSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing ConditionalTM2
namespace ClearedRound
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sourceRecord (order:List (Recount.Label R N Z))
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)):BestScan.Record :=
  ⟨WeightScan.clearedDot order t.box (weight),
    D*(newlyServed remaining t).card,
    Round.payload (Recount.sourceRow order t.box) (Bitmap.mask (newlyServed remaining t))⟩

theorem sourceRecord_value (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hn:order.Nodup)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hD:0<D) (hw:∀q,(weight q:ℚ)/D=WeightScan.labelCost costMid costLast q)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hpos:0<(newlyServed remaining t).card) (hcost:t.cost=gridBoxCost costMid costLast t.box) :
    BestScan.value (sourceRecord order weight D remaining t)=ratio remaining t := by
  have he:=WeightScan.sourceFraction_exact order ho hn (weight) (D) hD
    costMid costLast hw remaining t hpos hcost
  simpa [BestScan.value,sourceRecord,WeightScan.sourceFraction,Fraction.value] using he

def recordEmission (w:ℕ) (order:List (Recount.Label R N Z))
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool):List Bool :=
  if 0<(newlyServed remaining t).card then true::(BestLoad.wire w (sourceRecord order weight D remaining t)++tail) else tail

omit [∀i,Fintype (Z i)] in
theorem recordEmission_exact (w:ℕ) (order:List (Recount.Label R N Z))
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (remaining:Finset (Fin C))
    (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool) :
    CandidateBuild.emitted w (D) (Recount.sourceRow order t.box)
      (Bitmap.mask (newlyServed remaining t)) tail (order.map (weight))=
      recordEmission w order weight D remaining t tail := by
  simp [CandidateBuild.emitted,recordEmission,sourceRecord,MaskCount.ones_mask,WeightScan.clearedDot]

def sourceRecords (order:List (Recount.Label R N Z)) (weight:Recount.Label R N Z→ℕ) (D:ℕ)
    (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z))):List BestScan.Record :=
  (ts.filter fun t=>decide (0<(newlyServed remaining t).card)).map
    (sourceRecord order weight D remaining)

theorem sourceValid (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hnum:(sourceRecord order weight D remaining t).num<2^w)
    (hC:C<2^w) (hD:D<2^w)
    (hden:(sourceRecord order weight D remaining t).den<2^w) :
    TrialList.Valid w (D) (Recount.sourceRow order t.box) (Bitmap.mask remaining)
      (order.map (weight)) (Recount.sourceRequests order incidence) := by
  refine ⟨Recount.sourceRequest_valid order ho t.box incidence,?_,?_,hnum,?_,hD,?_⟩
  · simp [Recount.sourceRow]
  · simp [Recount.sourceRequests,Bitmap.mask_length]
  · simpa [Bitmap.mask_length] using hC
  · rw [TrialEvaluate.source_served order ho E incidence hinc remaining t hmark,MaskCount.ones_mask]
    exact hden

theorem sourceEmission (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)) (tail:List Bool)
    (hmark:∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c) :
    TrialList.emission w (D) (Recount.sourceRow order t.box) (Bitmap.mask remaining) tail
      (order.map (weight)) (Recount.sourceRequests order incidence)=
      recordEmission w order weight D remaining t tail := by
  rw [TrialList.emission,TrialEvaluate.source_served order ho E incidence hinc remaining t hmark,recordEmission_exact]

theorem sourceStream (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c) :
    TrialList.finalStream w (D) (TrialList.sourceBoxes order ts) (Bitmap.mask remaining) [false]
      (order.map (weight)) (Recount.sourceRequests order incidence)=
      BestScan.recordsWire w (sourceRecords order weight D remaining ts) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have htail:=ih (fun r hr=>hmark r (by simp [hr]))
    unfold TrialList.finalStream TrialList.sourceBoxes
    rw [List.reverse_cons,List.map_append,List.foldl_append]
    change TrialList.emission w (D) (Recount.sourceRow order t.box) (Bitmap.mask remaining)
       (TrialList.finalStream w (D) (TrialList.sourceBoxes order ts) (Bitmap.mask remaining) [false]
         (order.map (weight)) (Recount.sourceRequests order incidence))
         (order.map (weight)) (Recount.sourceRequests order incidence)=_
    rw [htail,sourceEmission w order ho weight D E incidence hinc remaining t _ (hmark t (by simp))]
    by_cases hp:0<(newlyServed remaining t).card
    · simp only [recordEmission,hp,ite_eq_left,sourceRecords,List.filter_cons,decide_eq_true_eq,List.map_cons,BestScan.recordsWire]
      rfl
    · simp only [recordEmission,hp,sourceRecords,List.filter_cons,decide_eq_true_eq]
      simp

theorem encoded_source_round (u:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hDpos:0<D) (hWeight:∀q,(weight q:ℚ)/D=WeightScan.labelCost costMid costLast q)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (current:GridBox R N Z) (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hcost:∀t∈ts,t.cost=gridBoxCost costMid costLast t.box)
    (hnum:∀t∈ts,(sourceRecord order weight D remaining t).num<2^u)
    (hC:C<2^u) (hD:D<2^u)
    (hden:∀t∈ts,(sourceRecord order weight D remaining t).den<2^u)
    (hpos:∃t∈ts,0<(newlyServed remaining t).card) :
    let f:=sourceRecord order weight D remaining
    let M:=2*order.length+2*C+2
    let boxes:=TrialList.sourceBoxes order ts
    let residual:=Bitmap.mask remaining
    let requests:=Recount.sourceRequests order incidence
    let weights:=order.map (weight)
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    let countRecords:=(sourceRecords order weight D remaining ts).length-1
    ∃ best,bestTrial remaining ts=some best ∧
      ∃ n≤DynamicRound.clock u M D order.length C boxes.length countRecords residual weights requests,
        Ticks (TM2.step DynamicRound.machine) n
          (DynamicRound.state (some (.evaluate .next)) none (DynamicRound.base (Recount.sourceRow order current) [false] (TrialList.queueWire boxes) static))
          (DynamicRound.state none none (DynamicRound.terminalOwners (2*u+1) (f best)
            (Recount.sourceRow order (unionGridBox current best.box))
            (Bitmap.mask (remaining\best.marks)) static)) := by
  intro f M boxes residual requests weights static countRecords
  let pos:=ts.filter fun t=>decide (0<(newlyServed remaining t).card)
  have hne:pos≠[]:=by
    intro he
    obtain ⟨t,ht,hp⟩:=hpos
    have hm:t∈pos:=List.mem_filter.mpr ⟨ht,decide_eq_true hp⟩
    rw [he] at hm
    simp at hm
  obtain ⟨a,bs,hf⟩:=List.exists_cons_of_ne_nil hne
  have hmemb:∀t∈a::bs,t∈ts ∧ 0<(newlyServed remaining t).card:=by
    intro t ht
    rw [←hf] at ht
    exact ⟨(List.mem_filter.mp ht).1,of_decide_eq_true (List.mem_filter.mp ht).2⟩
  have hg:∀t∈a::bs,BestScan.Good u M (f t):=by
    intro t ht
    obtain ⟨hm,hp⟩:=hmemb t ht
    exact ⟨hnum t hm,Nat.mul_pos hDpos hp,hden t hm,(by simp [f,sourceRecord,Round.payload,Recount.sourceRow,FieldParse.wire,Bitmap.mask_length];omega)⟩
  have ha:=hg a (by simp)
  have hbs:∀b∈bs.map f,BestScan.Good u M b:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    exact hg t (by simp [ht])
  obtain ⟨best,hbest⟩:=argmax_some (fun t=>-ratio remaining t) (xs:=a::bs) (by simp)
  have hsource:bestTrial remaining ts=some best:=by
    unfold bestTrial
    change argmax (fun t=>-ratio remaining t) pos=some best
    rw [hf,hbest]
  have he:=BestScan.argmax_map_value f (ratio remaining) (a::bs) (by
    intro t ht
    exact sourceRecord_value order ho hnd weight D costMid costLast hDpos hWeight remaining t (hmemb t ht).2 (hcost t (hmemb t ht).1))
  rw [hbest] at he
  simp only [List.map_cons,Option.map_some] at he
  rw [BestScan.fold_argmax (f a) (bs.map f) ha.2.1 (fun b hb=>(hbs b hb).2.1)] at he
  have he':(bs.map f).foldl BestScan.pick (f a)=f best:=Option.some.inj he
  have hsel:((bs.map f).foldl BestScan.pick (f a)).payload=
      Round.payload (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)):=by rw [he'];rfl
  have hs:sourceRecords order weight D remaining ts=(f a)::bs.map f:=by
    change pos.map f=_
    rw [hf];rfl
  have hstream:TrialList.finalStream (2*u+1) D boxes residual [false] weights requests=BestScan.scanWire u (f a) (bs.map f):=by
    rw [sourceStream (2*u+1) order ho weight D E incidence hinc remaining ts hmark,hs]
    rfl
  have hw:2^u≤2^(2*u+1):=Nat.pow_le_pow_right (by decide) (by omega)
  have hv:∀b∈boxes,TrialList.Valid (2*u+1) D b residual weights requests:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    have ht':t∈ts:=List.mem_reverse.mp ht
    exact sourceValid (2*u+1) order ho weight D E incidence hinc remaining t (hmark t ht')
      ((hnum t ht').trans_le hw) (hC.trans_le hw) (hD.trans_le hw) ((hden t ht').trans_le hw)
  have hK:(Recount.sourceRow order current).length=(Recount.sourceRow order best.box).length:=by simp [Recount.sourceRow]
  have hR:residual.length=(Bitmap.mask (newlyServed remaining best)).length:=by simp [residual,Bitmap.mask_length]
  obtain ⟨n,hn,hrun⟩:=DynamicRound.encoded_dynamic_round u M D boxes (Recount.sourceRow order current) residual
    (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)) weights requests (f a) (bs.map f)
    hv hstream ha hbs hsel hK hR
  have heR:remaining\newlyServed remaining best=remaining\best.marks:=by ext c;simp [newlyServed]
  rw [he',Round.rowUnion,show residual=Bitmap.mask remaining from rfl,Bitmap.mask_remove,heR] at hrun
  have hcount:countRecords=bs.length:=by
    change (sourceRecords order weight D remaining ts).length-1=_
    simp [hs]
  refine ⟨best,hsource,n,?_,hrun⟩
  simpa [boxes,residual,weights,TrialList.sourceBoxes,Bitmap.mask_length,Recount.sourceRow,hcount] using hn

end ClearedRound
end SharpSparseBases.Algorithm.Binary
