module
public import SharpSparseBases.AlgorithmMachineCellClassify
public import SharpSparseBases.AlgorithmMachineLevelMatch
public import SharpSparseBases.AlgorithmMachineSingleMaskSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassList
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | child (b:CellClassify.Bank) | queue | count | rev | target | saved | bit | dense
deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | run (p:CellClassify.Phase) | match (p:LevelMatch.Phase) | push | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def parseSlot:FieldParse.Bank→Bank
  | .stream=>.queue | .count=>.count | .rev=>.rev | .out=>.child (.eval (.build .box))
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def trialLayout:Layout CellClassify.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def matchSlot:LevelMatch.Bank→Bank
  | .flag=>.child (.classify .flag) | .level=>.child (.classify .level)
  | .target=>.target | .saved=>.saved | .out=>.bit
def matchLayout:Layout LevelMatch.Alphabet Alphabet:=
  ⟨⟨matchSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .queue (fun _ b=>b) (.goto fun | some true=>.parse (.length false) | _=>.done)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.run (.eval (.copy .incidence (.read false)))) (FieldParse.machine p)
  | .run p=>relocate trialLayout Phase.run (fun _=>.match .start) (CellClassify.machine p)
  | .match p=>relocate matchLayout Phase.match (fun _=>.push) (LevelMatch.machine p)
  | .push=>.pop .bit (fun _ b=>b) (.push .dense (fun r=>r.getD false) (.goto fun _=>.next))
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | next=>decide
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | run p=>rw [machine,relocate_calls];exact CellClassify.stack_calls p
  | «match» p=>rw [machine,relocate_calls];exact (LevelMatch.stack_calls p).trans (by decide)
  | push=>decide
  | done=>decide

def owners (box flag level bit dense:List Bool) (static:TrialEvaluate.Field→List Bool) (queue:List Bool) (target:ℕ):Bank→List Bool
  | .child b=>CellClassify.owners box [] static (fun _=>[]) flag level b
  | .queue=>queue | .target=>LevelMatch.tok target | .bit=>bit | .dense=>dense | _=>[]
def cfg (p:Option Phase) (r:Register) (box flag level bit dense:List Bool) (static:TrialEvaluate.Field→List Bool) (queue:List Bool) (target:ℕ):Cfg:=
  ⟨p,r,owners box flag level bit dense static queue target⟩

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
theorem nextStep (dense:List Bool) (target:ℕ) (static:TrialEvaluate.Field→List Bool) (queue:List Bool) (r:Register):
    TM2.step machine (cfg (some .next) r [] [] [] [] dense static (true::queue) target)=
      some (cfg (some (.parse (.length false))) (some true) [] [] [] [] dense static queue target):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (box dense queue:List Bool) (target:ℕ) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (4*box.length+4)
      (cfg (some (.parse (.length false))) (some true) [] [] [] [] dense static (FieldParse.wire box++queue) target)
      (cfg (some (.run (.eval (.copy .incidence (.read false))))) none box [] [] [] dense static queue target) := by
  have h:=FieldParse.encoded_forward_field box queue (some true)
  apply liftExact parseLayout Phase.parse (fun _=>.run (.eval (.copy .incidence (.read false)))) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | child b=>cases b with
      | eval b=>cases b with
        | build b=>cases b <;> first | rfl | exact (hj .out rfl).elim
        | _=>rfl
      | load b=>cases b <;> rfl
      | classify b=>cases b <;> rfl
    | queue=>exact (hj .stream rfl).elim
    | _=>rfl

def classBit (box residual:List Bool) (requests:List Recount.Request) (target:ℕ):Bool:=
  let c:=MaskCount.ones (TrialEvaluate.servedMask box residual requests)
  decide (2^target≤c ∧ c<2^(target+1))

theorem classifyRun (w target:ℕ) (box residual dense queue:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<box.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights box.length) requests residual
    ∃ b v, v≤w ∧ (b&&decide (v=target))=classBit box residual requests target ∧
      ∃n≤CellClassify.clock w box.length requests residual,Ticks (TM2.step machine) n
        (cfg (some (.run (.eval (.copy .incidence (.read false))))) none box [] [] [] dense static queue target)
        (cfg (some (.match .start)) none [] [b] (List.replicate v true) [] dense static queue target) := by
  intro static
  obtain ⟨b,v,hb,hv,hz,hvz,n,hn,ht⟩:=CellClassify.encoded_classify w box residual requests ha hres hw hc
  have hlen:(TrialEvaluate.servedMask box residual requests).length=residual.length:=by
    simp [TrialEvaluate.servedMask,List.length_zipWith,hres]
  have hvw:v≤w:=by
    cases b with
    | false=>simp [hvz rfl]
    | true=>
      have hcount:=MaskCount.ones_le_length (TrialEvaluate.servedMask box residual requests)
      rw [hlen] at hcount
      by_contra h
      have hpow:2^w≤2^v:=Nat.pow_le_pow_right (by decide) (by omega)
      have H:2^v≤MaskCount.ones (TrialEvaluate.servedMask box residual requests):=(hv rfl).1
      omega
  refine ⟨b,v,hvw,LevelMatch.class_bit_exact b v target _ hv hz,n,hn,?_⟩
  apply liftExact trialLayout Phase.run (fun _=>.match .start) CellClassify.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | child b=>exact (hj b rfl).elim
    | _=>rfl

theorem matchRun (b:Bool) (v target:ℕ) (dense queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    ∃n≤LevelMatch.clock v target,Ticks (TM2.step machine) n
      (cfg (some (.match .start)) none [] [b] (List.replicate v true) [] dense static queue target)
      (cfg (some .push) none [] [] [] [b&&decide (v=target)] dense static queue target) := by
  obtain ⟨n,hn,ht⟩:=LevelMatch.encoded_match b v target
  refine ⟨n,hn,?_⟩
  apply liftExact matchLayout Phase.match (fun _=>.push) LevelMatch.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | child b=>cases b with
      | classify b=>cases b <;> first | rfl | exact (hj .flag rfl).elim | exact (hj .level rfl).elim
      | load b=>cases b <;> rfl
      | eval b=>rfl
    | target=>exact (hj .target rfl).elim
    | bit=>exact (hj .out rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem pushStep (b:Bool) (dense queue:List Bool) (static:TrialEvaluate.Field→List Bool) (target:ℕ):
    TM2.step machine (cfg (some .push) none [] [] [] [b] dense static queue target)=
      some (cfg (some .next) (some b) [] [] [] [] (b::dense) static queue target):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

def oneClock (w K target:ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  1+4*K+4+CellClassify.clock w K requests residual+LevelMatch.clock w target+1

theorem oneClass (w target:ℕ) (box residual dense queue:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<box.length) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (r:Register):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights box.length) requests residual
    ∃n≤oneClock w box.length target requests residual,Ticks (TM2.step machine) n
      (cfg (some .next) r [] [] [] [] dense static (true::(FieldParse.wire box++queue)) target)
      (cfg (some .next) (some (classBit box residual requests target)) [] [] [] []
        (classBit box residual requests target::dense) static queue target) := by
  intro static
  have h1:=ticks_one (nextStep dense target static (FieldParse.wire box++queue) r)
  have h2:=parseRun box dense queue target static
  obtain ⟨b,v,hv,hbit,n,hn,h3⟩:=classifyRun w target box residual dense queue requests ha hres hw hc
  obtain ⟨m,hm,h4⟩:=matchRun b v target dense queue static
  have h5:=ticks_one (pushStep (b&&decide (v=target)) dense queue static target)
  rw [hbit] at h5 h4
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5⟩
  unfold oneClock LevelMatch.clock at *
  omega


def finalDense (boxes:List (List Bool)) (residual:List Bool) (requests:List Recount.Request) (target:ℕ) (tail:List Bool):List Bool:=
  boxes.foldl (fun acc box=>classBit box residual requests target::acc) tail

theorem allClasses (w K target:ℕ) (boxes:List (List Bool)) (residual dense:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<K) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈boxes,box.length=K) (r:Register):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights K) requests residual
    ∃n≤boxes.length*oneClock w K target requests residual,∃v,
      Ticks (TM2.step machine) n
        (cfg (some .next) r [] [] [] [] dense static (TrialList.queueWire boxes) target)
        (cfg (some .next) v [] [] [] [] (finalDense boxes residual requests target dense) static [false] target) := by
  intro static
  induction boxes generalizing dense r with
  | nil=>exact ⟨0,by simp,r,.nil _⟩
  | cons box bs ih=>
    have hbox:=hl box (by simp)
    obtain ⟨n,hn,h1⟩:=oneClass w target box residual dense (TrialList.queueWire bs) requests
      (by simpa [hbox] using ha) hres hw hc r
    rw [hbox] at hn h1
    obtain ⟨m,hm,v,h2⟩:=ih (classBit box residual requests target::dense) (fun b hb=>hl b (by simp [hb])) (some (classBit box residual requests target))
    refine ⟨n+m,?_,v,ticks_join h1 h2⟩
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

set_option linter.unusedSimpArgs false in
theorem endStep (r:Register) (dense:List Bool) (static:TrialEvaluate.Field→List Bool) (target:ℕ):
    TM2.step machine (cfg (some .next) r [] [] [] [] dense static [false] target)=
      some (cfg (some .done) (some false) [] [] [] [] dense static [] target):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem encoded_classes (w K target:ℕ) (boxes:List (List Bool)) (residual:List Bool) (requests:List Recount.Request)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<K) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w) (hl:∀box∈boxes,box.length=K) (r:Register):
    let static:=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights K) requests residual
    ∃n≤boxes.length*oneClock w K target requests residual+2,
      Ticks (TM2.step machine) n
        (cfg (some .next) r [] [] [] [] [] static (TrialList.queueWire boxes) target)
        (cfg none (some false) [] [] [] [] (finalDense boxes residual requests target []) static [] target) := by
  intro static
  obtain ⟨n,hn,v,h1⟩:=allClasses w K target boxes residual [] requests ha hres hw hc hl r
  have h2:=ticks_one (endStep v (finalDense boxes residual requests target []) static target)
  have h3:TM2.step machine (cfg (some .done) (some false) [] [] [] [] (finalDense boxes residual requests target []) static [] target)=
    some (cfg none (some false) [] [] [] [] (finalDense boxes residual requests target []) static [] target):=rfl
  refine ⟨n+1+1,by omega,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

theorem finalDense_eq (boxes:List (List Bool)) (residual:List Bool) (requests:List Recount.Request) (target:ℕ) (tail:List Bool):
    finalDense boxes residual requests target tail=(boxes.map (fun box=>classBit box residual requests target)).reverse++tail := by
  induction boxes generalizing tail with
  | nil=>rfl
  | cons box bs ih=>
    change finalDense bs residual requests target (classBit box residual requests target::tail)=_
    rw [ih]
    simp [List.append_assoc]

end SharpSparseBases.Algorithm.Binary.ClassList
