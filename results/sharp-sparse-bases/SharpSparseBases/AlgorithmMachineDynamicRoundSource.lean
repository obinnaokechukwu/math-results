module
public import SharpSparseBases.AlgorithmMachineDynamicRound
public import SharpSparseBases.AlgorithmMachineTrialListSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DynamicRound
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

theorem payloadLength (order:List (Recount.Label R N Z)) (frac:Recount.Label R N Z→Fraction)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z)) :
    (CandidateBuild.sourceRecord order frac remaining t).payload.length=2*order.length+2*C+2 := by
  simp [CandidateBuild.sourceRecord,Round.payload,Recount.sourceRow,FieldParse.wire,Bitmap.mask_length]
  omega

theorem source_dynamic_round_one_tape (u:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
    (frac:Recount.Label R N Z→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hfn:∀q,0≤(frac q).numerator) (hfv:∀q,(frac q).value=WeightScan.labelCost costMid costLast q)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (current:GridBox R N Z) (remaining:Finset (Fin C)) (ts:List (Trial (Fin C) (GridBox R N Z)))
    (hmark:∀t∈ts,∀ c,c∈t.marks ↔ c∈remaining ∧ boxCovers E t.box c)
    (hcost:∀t∈ts,t.cost=gridBoxCost costMid costLast t.box)
    (hnum:∀t∈ts,(CandidateBuild.sourceRecord order frac remaining t).num<2^u)
    (hC:C<2^u) (hD:WeightScan.commonDen frac<2^u)
    (hden:∀t∈ts,(CandidateBuild.sourceRecord order frac remaining t).den<2^u)
    (hpos:∃t∈ts,0<(newlyServed remaining t).card) :
    let f:=CandidateBuild.sourceRecord order frac remaining
    let M:=2*order.length+2*C+2
    let boxes:=TrialList.sourceBoxes order ts
    let residual:=Bitmap.mask remaining
    let requests:=Recount.sourceRequests order incidence
    let D:=WeightScan.commonDen frac
    let weights:=order.map (WeightScan.clearedWeight frac)
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights (2*u+1) weights).length
    let countRecords:=(TrialList.sourceRecords order frac remaining ts).length-1
    ∃ best,bestTrial remaining ts=some best ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock u M order.length C I W ts.length countRecords order.length,
        TrCfg (state none none (terminalOwners (2*u+1) (f best)
          (Recount.sourceRow order (unionGridBox current best.box))
          (Bitmap.mask (remaining\best.marks)) static)) z ∧
        Ticks (TM1.step (tr machine)) n (packedTape (inputSize (2*u+1) order.length C I W ts.length order.length)
          (state (some (.evaluate .next)) none (base (Recount.sourceRow order current) [false] (TrialList.queueWire boxes) static))) z := by
  intro f M boxes residual requests D weights static I W countRecords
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
    exact ⟨hnum t hm,Nat.mul_pos (WeightScan.commonDen_pos frac) hp,hden t hm,(payloadLength order frac remaining t).le⟩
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
    exact CandidateBuild.sourceRecord_value order ho hnd frac costMid costLast hfn hfv remaining t (hmemb t ht).2 (hcost t (hmemb t ht).1))
  rw [hbest] at he
  simp only [List.map_cons,Option.map_some] at he
  rw [BestScan.fold_argmax (f a) (bs.map f) ha.2.1 (fun b hb=>(hbs b hb).2.1)] at he
  have he':(bs.map f).foldl BestScan.pick (f a)=f best:=Option.some.inj he
  have hsel:((bs.map f).foldl BestScan.pick (f a)).payload=
      Round.payload (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)):=by rw [he'];rfl
  have hs:TrialList.sourceRecords order frac remaining ts=(f a)::bs.map f:=by
    change pos.map f=_
    rw [hf];rfl
  have hstream:TrialList.finalStream (2*u+1) D boxes residual [false] weights requests=BestScan.scanWire u (f a) (bs.map f):=by
    rw [TrialList.sourceStream (2*u+1) order ho frac E incidence hinc remaining ts hmark,hs]
    rfl
  have hw:2^u≤2^(2*u+1):=Nat.pow_le_pow_right (by decide) (by omega)
  have hv:∀b∈boxes,TrialList.Valid (2*u+1) D b residual weights requests:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    have ht':t∈ts:=List.mem_reverse.mp ht
    exact TrialList.sourceValid (2*u+1) order ho frac E incidence hinc remaining t (hmark t ht')
      ((hnum t ht').trans_le hw) (hC.trans_le hw) (hD.trans_le hw) ((hden t ht').trans_le hw)
  have hr:requests.length=residual.length:=by simp [requests,residual,Recount.sourceRequests,Bitmap.mask_length]
  have hK:(Recount.sourceRow order current).length=(Recount.sourceRow order best.box).length:=by simp [Recount.sourceRow]
  have hR:residual.length=(Bitmap.mask (newlyServed remaining best)).length:=by simp [residual,Bitmap.mask_length]
  obtain ⟨z,n,hn,hrel,hrun⟩:=encoded_dynamic_round_one_tape u M D boxes (Recount.sourceRow order current) residual
    (Recount.sourceRow order best.box) (Bitmap.mask (newlyServed remaining best)) weights requests (f a) (bs.map f)
    hr hv hstream ha hbs hsel hK hR
  have heR:remaining\newlyServed remaining best=remaining\best.marks:=by ext c;simp [newlyServed]
  rw [he',Round.rowUnion,show residual=Bitmap.mask remaining from rfl,Bitmap.mask_remove,heR] at hrel
  have hcount:countRecords=bs.length:=by
    change (TrialList.sourceRecords order frac remaining ts).length-1=_
    simp [hs]
  refine ⟨best,hsource,z,n,?_,hrel,?_⟩
  · simpa [boxes,residual,weights,TrialList.sourceBoxes,Bitmap.mask_length,Recount.sourceRow,hcount] using hn
  · simpa [boxes,residual,weights,TrialList.sourceBoxes,Bitmap.mask_length,Recount.sourceRow] using hrun

end SharpSparseBases.Algorithm.Binary.DynamicRound
