module
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
public import SharpSparseBases.AlgorithmMachineCellClassify
import Mathlib.Tactic
/-! Actual positive-mask filter. A forward queue is physically parsed; the
candidate is copied, classified on current residual, and emitted only if the
actual positive flag is set. The resulting queue is in reverse order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingletonPositive
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | input | out | count | rev | word | emitCount | emitRev
  | saved | copyRev | child (b:CellClassify.Bank) deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | copy (p:CopyWord.Phase)
  | test (p:CellClassify.Phase) | flag | level (positive:Bool) | clear
  | emit (p:FieldEmit.Phase) | marker | done deriving DecidableEq, Repr
instance : Inhabited Phase := ⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def boxKey:Bank:=.child (.eval (.build .box))
def flagKey:Bank:=.child (.classify .flag)
def levelKey:Bank:=.child (.classify .level)
def parseSlot:FieldParse.Bank→Bank | .stream=>.input | .count=>.count | .rev=>.rev | .out=>.word
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>.word | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CopyWord.Bank→Bank | .source=>.word | .saved=>.saved | .reverseCopy=>.copyRev | .forwardCopy=>boxKey
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def testLayout:Layout CellClassify.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .input (fun _ b=>b) (.goto fun | some true=>.parse (.length false) | _=>.done)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.copy (.read false)) (FieldParse.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.test (.eval (.copy .incidence (.read false)))) (CopyWord.machine p)
  | .test p=>relocate testLayout Phase.test (fun _=>.flag) (CellClassify.machine p)
  | .flag=>.pop flagKey (fun _ b=>b) (.goto fun b=>.level (b.getD false))
  | .level b=>.pop levelKey (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.level b) (.goto fun _=>if b then .emit .read else .clear))
  | .clear=>.pop .word (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.next))
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.next)
  | .done=>.halt
def owners (input word box flag level out:List Bool) (static:TrialEvaluate.Field→List Bool):Bank→List Bool
  | .input=>input | .word=>word | .out=>out
  | .child b=>CellClassify.owners box [] static (fun _=>[]) flag level b
  | _=>[]
def cfg (p:Option Phase) (v:Register) (input word box flag level out:List Bool)
    (static:TrialEvaluate.Field→List Bool):Cfg:=⟨p,v,owners input word box flag level out static⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | test p=>rw [machine,relocate_calls];exact CellClassify.stack_calls p
  | emit p=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls p).trans (by decide)
  | level b=>cases b <;> decide
  | _=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht


set_option linter.unusedSimpArgs false in
theorem nextStep (xs tail:List Bool) (v:Register) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .next) v (true::xs) [] [] [] [] tail static)=
      some (cfg (some (.parse (.length false))) (some true) xs [] [] [] [] tail static):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem parseRun (word xs tail:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (4*word.length+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire word++xs) [] [] [] [] tail static)
      (cfg (some (.copy (.read false))) none xs word [] [] [] tail static):=by
  apply liftExact parseLayout Phase.parse (fun _=>.copy (.read false)) FieldParse.machine (fun _=>rfl)
    (FieldParse.encoded_forward_field word xs (some true))
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .out rfl).elim
theorem copyRun (word xs tail:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (3*word.length+4)
      (cfg (some (.copy (.read false))) none xs word [] [] [] tail static)
      (cfg (some (.test (.eval (.copy .incidence (.read false))))) none xs word word [] [] tail static):=by
  apply liftExact copyLayout Phase.copy (fun _=>.test (.eval (.copy .incidence (.read false))))
    CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy word none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | child b=>cases b with
      | eval b=>cases b with
        | build b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
        | _=>rfl
      | load b=>cases b <;> rfl
      | classify b=>cases b <;> rfl
    | _=>rfl
theorem testRun (w:ℕ) (word xs tail residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<word.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights word.length) requests residual
    let c:=MaskCount.ones (TrialEvaluate.servedMask word residual requests)
    ∃ b v,(b=true↔0<c) ∧ v≤c ∧ ∃n≤CellClassify.clock w word.length requests residual,
      Ticks (TM2.step machine) n
      (cfg (some (.test (.eval (.copy .incidence (.read false))))) none xs word word [] [] tail static)
      (cfg (some .flag) none xs word [] [b] (List.replicate v true) tail static):=by
  intro static c
  obtain ⟨b,v,hb,hv,hzero,hvzero,n,hn,h⟩:=CellClassify.encoded_classify w word residual requests ha hres hw hc
  refine ⟨b,v,hb,?_,n,hn,?_⟩
  · cases b
    · have he:=hvzero rfl;omega
    · have hle:2^v≤c:=(hv rfl).1
      have hv':v≤2^v:=by exact Nat.le_of_lt (Nat.lt_two_pow_self)
      omega
  · apply liftExact testLayout Phase.test (fun _=>.flag) CellClassify.machine (fun _=>rfl) h
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
    · funext k;change List.map id _ = _;rw [List.map_id];rfl
    · intro j hj;cases j with
      | child b=>exact (hj b rfl).elim
      | _=>rfl


set_option linter.unusedSimpArgs false in
theorem flagStep (b:Bool) (xs word level tail:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .flag) none xs word [] [b] level tail static)=
      some (cfg (some (.level b)) (some b) xs word [] [] level tail static):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,flagKey,CellClassify.owners,Function.update]
  funext k; cases k with
  | child k=>cases k with
    | classify k=>cases k <;> rfl
    | load k=>cases k <;> rfl
    | _=>rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem levelRun (b:Bool) (xs word level tail:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    Ticks (TM2.step machine) (level.length+1)
      (cfg (some (.level b)) r xs word [] [] level tail static)
      (cfg (some (if b then .emit .read else .clear)) none xs word [] [] [] tail static):=by
  induction level generalizing r with
  | nil=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,levelKey,CellClassify.owners,Function.update])
  | cons x level ih=>
    have h:TM2.step machine (cfg (some (.level b)) r xs word [] [] (x::level) tail static)=
        some (cfg (some (.level b)) (some x) xs word [] [] level tail static):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,levelKey,CellClassify.owners,Function.update]
      funext k;cases k with
      | child k=>cases k with
        | classify k=>cases k <;> rfl
        | load k=>cases k <;> rfl
        | _=>rfl
      | _=>rfl
    simpa [Nat.add_comm] using ticks_join (ticks_one h) (ih (some x))
set_option linter.unusedSimpArgs false in
theorem clearRun (xs word tail:List Bool) (static:TrialEvaluate.Field→List Bool) (r:Register):
    Ticks (TM2.step machine) (word.length+1)
      (cfg (some .clear) r xs word [] [] [] tail static)
      (cfg (some .next) none xs [] [] [] [] tail static):=by
  induction word generalizing r with
  | nil=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update])
  | cons x word ih=>
    have h:TM2.step machine (cfg (some .clear) r xs (x::word) [] [] [] tail static)=
        some (cfg (some .clear) (some x) xs word [] [] [] tail static):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    simpa [Nat.add_comm] using ticks_join (ticks_one h) (ih (some x))
theorem emitRun (word xs tail:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (3*word.length+5)
      (cfg (some (.emit .read)) none xs word [] [] [] tail static)
      (cfg (some .marker) none xs [] [] [] [] (FieldParse.wire word++tail) static):=by
  apply liftExact emitLayout Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl)
    (FieldEmit.encoded_field word tail none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j <;> first | rfl | exact (hj .word rfl).elim | exact (hj .out rfl).elim
set_option linter.unusedSimpArgs false in
theorem markerStep (xs tail:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .marker) none xs [] [] [] [] tail static)=
      some (cfg (some .next) none xs [] [] [] [] (true::tail) static):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
def positive (word residual:List Bool) (requests:List Recount.Request):Bool:=
  decide (0<MaskCount.ones (TrialEvaluate.servedMask word residual requests))
def price (w K:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  CellClassify.clock w K requests residual+10*K+residual.length+17
theorem oneField (w:ℕ) (word xs tail residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<word.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (r:Register):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights word.length) requests residual
    ∃n≤price w word.length requests residual,Ticks (TM2.step machine) n
      (cfg (some .next) r (true::(FieldParse.wire word++xs)) [] [] [] [] tail static)
      (cfg (some .next) none xs [] [] [] []
        (if positive word residual requests then true::(FieldParse.wire word++tail) else tail) static):=by
  intro static
  have h1:=ticks_one (nextStep (FieldParse.wire word++xs) tail r static)
  have h2:=parseRun word xs tail static
  have h3:=copyRun word xs tail static
  obtain ⟨b,v,hb,hv,n,hn,h4⟩:=testRun w word xs tail residual requests ha hres hw hc
  have he:b=positive word residual requests:=by apply Bool.eq_iff_iff.mpr;simpa [positive] using hb
  have hc' : v≤residual.length:=hv.trans ((MaskCount.ones_le_length _).trans_eq (by simp [TrialEvaluate.servedMask,List.length_zipWith,hres]))
  have h5:=ticks_one (flagStep b xs word (List.replicate v true) tail static)
  have h6:=levelRun b xs word (List.replicate v true) tail static (some b)
  simp only [List.length_replicate] at h6
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
  rw [←he]
  cases b
  · simp only [Bool.false_eq_true,ite_false] at h ⊢
    have h7:=clearRun xs word tail static none
    refine ⟨_,?_,ticks_join h h7⟩
    unfold price
    omega
  · simp only [ite_true] at h ⊢
    have h7:=emitRun word xs tail static
    have h8:=ticks_one (markerStep xs (FieldParse.wire word++tail) static)
    refine ⟨_,?_,ticks_join (ticks_join h h7) h8⟩
    unfold price
    omega

theorem allFields (w K:ℕ) (xs:List (List Bool)) (tail residual:List Bool)
    (requests:List Recount.Request) (hlen:∀word∈xs,word.length=K)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<K) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (r:Register):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights K) requests residual
    ∃n≤xs.length*price w K requests residual,Ticks (TM2.step machine) n
      (cfg (some .next) r (TrialList.queueWire xs) [] [] [] [] tail static)
      (cfg (some .next) (if xs=[] then r else none) [false] [] [] [] []
        (ReverseFieldQueue.pushed (xs.filter (fun word=>positive word residual requests)) tail) static):=by
  intro static
  induction xs generalizing tail r with
  | nil=>exact ⟨0,by simp,.nil _⟩
  | cons word xs ih=>
    have hword:=hlen word (List.mem_cons_self ..)
    obtain ⟨n,hn,h1⟩:=oneField w word (TrialList.queueWire xs) tail residual requests
      (by simpa [hword] using ha) hres hw hc r
    simp only [hword] at hn h1
    let tail':=if positive word residual requests then true::(FieldParse.wire word++tail) else tail
    obtain ⟨m,hm,h2⟩:=ih tail' (fun b hb=>hlen b (List.mem_cons_of_mem _ hb)) none
    have ht:=ticks_join h1 h2
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul];omega
    · simp only [TrialList.queueWire,List.cons_ne_nil,ite_false,ite_self] at ht ⊢
      cases h:positive word residual requests <;>
        simpa [tail',h,ReverseFieldQueue.pushed,List.reverse_cons,List.flatMap_append,List.append_assoc] using ht

set_option linter.unusedSimpArgs false in
theorem endStep (tail:List Bool) (r:Register) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some .next) r [false] [] [] [] [] tail static)=
      some (cfg (some .done) (some false) [] [] [] [] [] tail static):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext k;cases k <;> rfl

theorem encoded_filter (w K:ℕ) (xs:List (List Bool)) (residual:List Bool)
    (requests:List Recount.Request) (hlen:∀word∈xs,word.length=K)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<K) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights K) requests residual
    ∃n≤xs.length*price w K requests residual+2,Ticks (TM2.step machine) n
      (cfg (some .next) none (TrialList.queueWire xs) [] [] [] [] [false] static)
      (cfg none (some false) [] [] [] [] []
        (TrialList.queueWire (xs.filter (fun word=>positive word residual requests)).reverse) static):=by
  intro static
  obtain ⟨n,hn,h1⟩:=allFields w K xs [false] residual requests hlen ha hres hw hc none
  simp only [ite_self,ReverseFieldQueue.pushed_queue] at h1
  let out:=TrialList.queueWire (xs.filter (fun word=>positive word residual requests)).reverse
  have h2:=ticks_one (endStep out none static)
  have h3:TM2.step machine (cfg (some .done) (some false) [] [] [] [] [] out static)=
      some (cfg none (some false) [] [] [] [] [] out static):=rfl
  exact ⟨n+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
end SharpSparseBases.Algorithm.Binary.SingletonPositive
