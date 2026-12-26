module
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkStep
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
import Mathlib.Tactic
/-! Actual repeated pivot column marks: one physical low/high rank pair
runs through every last-coordinate rank. Existing reusable source stage
produces each mark word from the original incidence, not a supplied
column table. Framed words are prepended, then reversed by paid parsing. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | step (b:PivotColumnMarkStep.Bank) | queue (b:ReverseFieldQueue.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | step (p:PivotColumnMarkStep.Phase) | advance | reverse (p:ReverseFieldQueue.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def stepLayout:Layout PivotColumnMarkStep.Alphabet Alphabet:=
  ⟨⟨Bank.step,fun _ _ h=>Bank.step.inj h⟩,fun _=>Equiv.refl Bool⟩
def queueSlot:ReverseFieldQueue.Bank→Bank | .input=>.step .out | b=>.queue b
def queueLayout:Layout ReverseFieldQueue.Alphabet Alphabet:=
  ⟨⟨queueSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .step p=>relocate stepLayout Phase.step (fun _=>.advance) (PivotColumnMarkStep.machine p)
  | .advance=>.pop (.step (.hot .hi)) (fun _ b=>b) (.branch Option.isSome
      (.push (.step (.hot .lo)) (fun _=>false) (.goto fun _=>.step (.hot (.read true)))) (.goto fun _=>.reverse .next))
  | .reverse p=>relocate queueLayout Phase.reverse (fun _=>.done) (ReverseFieldQueue.machine p)
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n false
def owners (lo hi:ℕ) (row mid inc out final:List Bool):Bank→List Bool
  | .step b=>PivotColumnMarkStep.owners (tok lo) (tok hi) row mid (fun _=>[]) inc [] [] out b
  | .queue .out=>final | .queue _=>[]
def cfg (q:Option Phase) (v:Register) (lo hi:ℕ) (row mid inc out final:List Bool):Cfg:=
  ⟨q,v,owners lo hi row mid inc out final⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | step p=>rw [machine,relocate_calls];exact PivotColumnMarkStep.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact (ReverseFieldQueue.stack_calls p).trans (by decide)
  | _=>decide

theorem oneColumn (lo hi:ℕ) (row mid out:List Bool) (cs:List Recount.Request) (v:Register)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<(row++mid++AxisOneHot.oneHot lo hi).length):
    let last:=AxisOneHot.oneHot lo hi
    let box:=row++mid++last
    let inc:=Recount.recountWire cs
    let marks:=cs.map (Recount.requestHit box)
    ∃n≤2*(lo+hi)+6+3*row.length+4+3*mid.length+4+
      (2*(row.length+mid.length+last.length)+13+2*inc.length+3+Recount.clock cs+1)+
      3*marks.length+5+1+box.length+2,
      Ticks (TM2.step machine) n
      (cfg (some (.step (.hot (.read true)))) v lo hi row mid inc out [false])
      (cfg (some .advance) none lo hi row mid inc (true::FieldParse.wire marks++out) [false]):=by
  intro last box inc marks
  have hv:∀q∈cs,∀c∈q,∀i∈c,i<(row++mid++AxisOneHot.oneHot (tok lo).length (tok hi).length).length:=by
    simpa [tok] using h
  obtain ⟨n,hn,hr⟩:=PivotColumnMarkStep.encoded_column (tok lo) (tok hi) row mid out cs v hv
  simp only [tok,List.length_replicate] at hn hr
  have hrel:Related stepLayout Phase.step (fun _=>.advance)
      (PivotColumnMarkStep.cfg (some (.hot (.read true))) v (tok lo) (tok hi) row mid (fun _=>[]) inc [] [] out)
      (cfg (some (.step (.hot (.read true)))) v lo hi row mid inc out [false]):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  have H:Ticks (TM2.step PivotColumnMarkStep.machine) n
    (PivotColumnMarkStep.cfg (some (.hot (.read true))) v (tok lo) (tok hi) row mid (fun _=>[]) inc [] [] out)
    (PivotColumnMarkStep.cfg none none (tok lo) (tok hi) row mid (fun _=>[]) inc [] [] (true::FieldParse.wire marks++out)):=hr
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next stepLayout Phase.step (fun _=>.advance)
    PivotColumnMarkStep.machine machine (fun _=>rfl) H hrel
  have he:s=owners lo hi row mid inc (true::FieldParse.wire marks++out) [false]:=by
    funext b
    cases b with
    | step b=>
      have hq:=congrFun hp b
      change List.map id _=_ at hq
      rw [List.map_id] at hq
      exact hq
    | queue b=>rw [hf _ (by intro j h;change Bank.queue b=Bank.step j at h;cases h)];cases b <;> rfl
  rw [he] at ht
  exact ⟨n,hn,ht⟩

set_option linter.unusedSimpArgs false in
theorem advanceStep (lo hi:ℕ) (row mid inc out:List Bool):
    TM2.step machine (cfg (some .advance) none lo (hi+1) row mid inc out [false])=
      some (cfg (some (.step (.hot (.read true)))) (some false) (lo+1) hi row mid inc out [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,List.replicate_succ,
    PivotColumnMarkStep.owners,AxisOneHot.owners,Function.update]
  funext k;cases k with
  | step b=>cases b with
    | hot b=>cases b <;> rfl
    | _=>rfl
  | queue b=>cases b <;> rfl
set_option linter.unusedSimpArgs false in
theorem advanceEnd (lo:ℕ) (row mid inc out:List Bool):
    TM2.step machine (cfg (some .advance) none lo 0 row mid inc out [false])=
      some (cfg (some (.reverse .next)) none lo 0 row mid inc out [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,List.replicate_succ,
    PivotColumnMarkStep.owners,AxisOneHot.owners,Function.update]

def columnWord (N y:ℕ) (row mid:List Bool) (cs:List Recount.Request):List Bool:=
  cs.map (Recount.requestHit (row++mid++AxisOneHot.oneHot y (N-y-1)))
def wordsFrom (N y count:ℕ) (row mid:List Bool) (cs:List Recount.Request):List (List Bool):=
  (List.range' y count).map fun j=>columnWord N j row mid cs
def price (N row mid:ℕ) (cs:List Recount.Request):ℕ:=
  2*N+6+3*row+4+3*mid+4+(2*(row+mid+N)+13+2*(Recount.recountWire cs).length+3+Recount.clock cs+1)+
    3*cs.length+5+1+(row+mid+N)+2+1

theorem collect (N lo:ℕ) (hlo:lo<N) (row mid:List Bool) (cs:List Recount.Request) (out:List Bool) (v:Register)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length+mid.length+N):
    ∃n≤(N-lo)*price N row.length mid.length cs,Ticks (TM2.step machine) n
      (cfg (some (.step (.hot (.read true)))) v lo (N-lo-1) row mid (Recount.recountWire cs) out [false])
      (cfg (some (.reverse .next)) none (N-1) 0 row mid (Recount.recountWire cs)
        ((wordsFrom N lo (N-lo) row mid cs).reverse.flatMap (fun w=>true::FieldParse.wire w)++out) [false]):=by
  let hi:=N-lo-1
  let last:=AxisOneHot.oneHot lo hi
  have hl:last.length=N:=by simp [last,hi,AxisOneHot.oneHot];omega
  have hv:∀q∈cs,∀c∈q,∀i∈c,i<(row++mid++last).length:=by simpa [hl,List.length_append,Nat.add_assoc] using h
  obtain ⟨n,hn,hr⟩:=oneColumn lo hi row mid out cs v hv
  have hprice:n+1≤price N row.length mid.length cs:=by
    have hh:lo+hi+1=N:=by dsimp [hi];omega
    change n≤_ at hn
    unfold price
    simp only [List.length_map,List.length_append] at hn
    rw [show (AxisOneHot.oneHot lo hi).length=N from hl] at hn
    omega
  have hm:columnWord N lo row mid cs=cs.map (Recount.requestHit (row++mid++last)):=rfl
  rw [←hm] at hr
  have hsplit:(List.range' lo (N-lo))=lo::List.range' (lo+1) (N-lo-1):=by
    rw [show N-lo=(N-lo-1)+1 by omega,List.range'_succ]
    simp
  rw [wordsFrom,hsplit,List.map_cons,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  by_cases he:lo+1=N
  · have hz:hi=0:=by dsimp [hi];omega
    rw [hz] at hr
    have h1:=ticks_one (advanceEnd lo row mid (Recount.recountWire cs) (true::FieldParse.wire (columnWord N lo row mid cs)++out))
    have hh:N-lo-1=0:=by omega
    have hL:N-1=lo:=by omega
    rw [hh,hL]
    refine ⟨n+1,?_,by simpa using ticks_join hr h1⟩
    rw [show N-lo=1 by omega,one_mul]
    exact hprice
  · have hhi:hi=(N-(lo+1)-1)+1:=by dsimp [hi];omega
    have h1:=ticks_one (advanceStep lo (N-(lo+1)-1) row mid (Recount.recountWire cs)
      (true::FieldParse.wire (columnWord N lo row mid cs)++out))
    rw [←hhi] at h1
    obtain ⟨m,hm',ht⟩:=collect N (lo+1) (by omega) row mid cs
      (true::FieldParse.wire (columnWord N lo row mid cs)++out) (some false) h
    refine ⟨n+1+m,?_,?_⟩
    · rw [show N-lo=(N-(lo+1))+1 by omega,Nat.add_mul,one_mul]
      omega
    · have hL:N-lo-1=N-(lo+1):=by omega
      rw [hL]
      have hh:=ticks_join (ticks_join hr h1) ht
      rw [show hi=N-(lo+1) by dsimp [hi];omega] at hh
      simpa [wordsFrom] using hh
termination_by N-lo
decreasing_by omega
end SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop

namespace SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

theorem queueWire_eq (xs:List (List Bool)):
    xs.flatMap (fun w=>true::FieldParse.wire w)++[false]=TrialList.queueWire xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [TrialList.queueWire,List.flatMap_cons,List.append_assoc,ih]

theorem reverseStage (lo:ℕ) (row mid inc:List Bool) (xs:List (List Bool)):
    Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum+2)
      (cfg (some (.reverse .next)) none lo 0 row mid inc (TrialList.queueWire xs) [false])
      (cfg (some .done) (some false) lo 0 row mid inc [] (TrialList.queueWire xs.reverse)):=by
  have h:=ReverseFieldQueue.encoded_reverse xs
  have hr:Related queueLayout Phase.reverse (fun _=>.done) (ReverseFieldQueue.cfg (some .next) none (TrialList.queueWire xs) [] [false])
    (cfg (some (.reverse .next)) none lo 0 row mid inc (TrialList.queueWire xs) [false]):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next queueLayout Phase.reverse (fun _=>.done) ReverseFieldQueue.machine machine (fun _=>rfl) h hr
  have he:s=owners lo 0 row mid inc [] (TrialList.queueWire xs.reverse):=by
    funext k
    by_cases hk:∃b,k=queueLayout.slot b
    · obtain ⟨b,rfl⟩:=hk
      have H:=congrFun hp b
      change List.map id _=_ at H
      rw [List.map_id] at H
      cases b <;> exact H
    · have hh:∀b,k≠queueLayout.slot b:=fun b hb=>hk ⟨b,hb⟩
      rw [hf k hh]
      cases k with
      | step b=>cases b with
        | out=>exact (hk ⟨.input,rfl⟩).elim
        | _=>rfl
      | queue b=>cases b with
        | out=>exact (hk ⟨.out,rfl⟩).elim
        | _=>rfl
  rw [he] at ht
  exact ht

theorem encoded_all_columns (N:ℕ) (hN:0<N) (row mid:List Bool) (cs:List Recount.Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length+mid.length+N):
    let xs:=wordsFrom N 0 N row mid cs
    ∃n≤N*price N row.length mid.length cs+N*(7*cs.length+11)+3,
      Ticks (TM2.step machine) n
      (cfg (some (.step (.hot (.read true)))) none 0 (N-1) row mid (Recount.recountWire cs) [false] [false])
      (cfg none (some false) (N-1) 0 row mid (Recount.recountWire cs) [] (TrialList.queueWire xs)):=by
  intro xs
  obtain ⟨n,hn,h1⟩:=collect N 0 hN row mid cs [false] none h
  simp only [Nat.sub_zero] at hn h1
  rw [queueWire_eq] at h1
  have h2:=reverseStage (N-1) row mid (Recount.recountWire cs) xs.reverse
  rw [List.reverse_reverse] at h2
  have hL:(xs.reverse.map (fun x=>7*x.length+11)).sum=N*(7*cs.length+11):=by
    unfold xs wordsFrom
    simp [List.map_reverse,List.map_map,Function.comp_def,columnWord]
  have h3:TM2.step machine (cfg (some .done) (some false) (N-1) 0 row mid (Recount.recountWire cs) [] (TrialList.queueWire xs))=
    some (cfg none (some false) (N-1) 0 row mid (Recount.recountWire cs) [] (TrialList.queueWire xs)):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  rw [hL]
  omega

end SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop
