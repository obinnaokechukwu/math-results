module
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
public import SharpSparseBases.AlgorithmMachineFieldParse
import Mathlib.Tactic
/-! Actual physical loop evaluating a serialized list of generated box
masks on one current residual. Each mask is parsed on the actual shared
box owner, then the complete TrialEvaluate machine computes all marks,
ratio and record or physically skips it. Static tables and current
residual are preserved; the accumulating output stream is reused
without resetting or supplied scores. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TrialList
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | child (b:TrialEvaluate.Bank) | queue | count | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | run (p:TrialEvaluate.Phase) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def parseSlot:FieldParse.Bank→Bank
  | .stream=>.queue | .count=>.count | .rev=>.rev | .out=>.child (.build .box)
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def trialLayout:Layout TrialEvaluate.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .queue (fun _ b=>b) (.goto fun | some true=>.parse (.length false) | _=>.done)
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.run (.copy .incidence (.read false))) (FieldParse.machine p)
  | .run p=>relocate trialLayout Phase.run (fun _=>.next) (TrialEvaluate.machine p)
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | next=>decide
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | run p=>rw [machine,relocate_calls];exact TrialEvaluate.stack_calls p
  | done=>decide

def owners (box tail:List Bool) (static:TrialEvaluate.Field→List Bool) (queue:List Bool):Bank→List Bool
  | .child b=>TrialEvaluate.initialOwners box tail static b
  | .queue=>queue | _=>[]
def cfg (p:Option Phase) (r:Register) (box tail:List Bool) (static:TrialEvaluate.Field→List Bool) (queue:List Bool):Cfg:=
  ⟨p,r,owners box tail static queue⟩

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
theorem nextStep (tail:List Bool) (static:TrialEvaluate.Field→List Bool) (queue:List Bool) (r:Register):
    TM2.step machine (cfg (some .next) r [] tail static (true::queue))=
      some (cfg (some (.parse (.length false))) (some true) [] tail static queue):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem parseRun (box tail queue:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step machine) (4*box.length+4)
      (cfg (some (.parse (.length false))) (some true) [] tail static (FieldParse.wire box++queue))
      (cfg (some (.run (.copy .incidence (.read false)))) none box tail static queue) := by
  have h:=FieldParse.encoded_forward_field box queue (some true)
  apply liftExact parseLayout Phase.parse (fun _=>.run (.copy .incidence (.read false))) FieldParse.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | child b=>cases b with
      | build b=>cases b <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
    | queue=>exact (hj .stream rfl).elim
    | _=>rfl

def Valid (w D:ℕ) (box residual:List Bool) (weights:List ℕ) (requests:List Recount.Request):Prop:=
  (∀q∈requests,∀c∈q,∀i∈c,i<box.length) ∧ box.length=weights.length ∧
  requests.length=residual.length ∧ WeightScan.dot box weights<2^w ∧
  residual.length<2^w ∧ D<2^w ∧ D*MaskCount.ones (TrialEvaluate.servedMask box residual requests)<2^w

def emission (w D:ℕ) (box residual tail:List Bool) (weights:List ℕ) (requests:List Recount.Request):List Bool:=
  CandidateBuild.emitted w D box (TrialEvaluate.servedMask box residual requests) tail weights

theorem trialRun (w D:ℕ) (box tail residual queue:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:Valid w D box residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    ∃ n≤TrialEvaluate.clock w D box.length weights requests residual,
      Ticks (TM2.step machine) n (cfg (some (.run (.copy .incidence (.read false)))) none box tail static queue)
        (cfg (some .next) none [] (emission w D box residual tail weights requests) static queue) := by
  intro static
  obtain ⟨ha,he,hr,hn,hm,hd,hp⟩:=h
  obtain ⟨n,hn',ht⟩:=TrialEvaluate.encoded_evaluate w D box tail residual weights requests ha he hr hn hm hd hp
  refine ⟨n,hn',?_⟩
  apply liftExact trialLayout Phase.run (fun _=>.next) TrialEvaluate.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · intro j hj
    cases j with
    | child b=>exact (hj b rfl).elim
    | _=>rfl

def oneClock (w D K:ℕ) (residual:List Bool) (weights:List ℕ) (requests:List Recount.Request):ℕ:=
  1+4*K+4+TrialEvaluate.clock w D K weights requests residual

theorem oneTrial (w D:ℕ) (box tail residual queue:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:Valid w D box residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    ∃ n≤oneClock w D box.length residual weights requests,
      Ticks (TM2.step machine) n (cfg (some .next) none [] tail static (true::(FieldParse.wire box++queue)))
        (cfg (some .next) none [] (emission w D box residual tail weights requests) static queue) := by
  intro static
  have h1:=ticks_one (nextStep tail static (FieldParse.wire box++queue) none)
  have h2:=parseRun box tail queue static
  obtain ⟨n,hn,h3⟩:=trialRun w D box tail residual queue weights requests h
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) h3⟩
  unfold oneClock
  omega

def queueWire : List (List Bool)→List Bool
  | []=>[false]
  | b::bs=>true::FieldParse.wire b++queueWire bs
def finalStream (w D:ℕ) (boxes:List (List Bool)) (residual tail:List Bool) (weights:List ℕ) (requests:List Recount.Request):List Bool:=
  boxes.foldl (fun tail box=>emission w D box residual tail weights requests) tail

theorem allTrials (w D:ℕ) (boxes:List (List Bool)) (tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀box∈boxes,Valid w D box residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    ∃ n≤boxes.length*oneClock w D weights.length residual weights requests,
      Ticks (TM2.step machine) n (cfg (some .next) none [] tail static (queueWire boxes))
        (cfg (some .next) none [] (finalStream w D boxes residual tail weights requests) static [false]) := by
  intro static
  induction boxes generalizing tail with
  | nil=>exact ⟨0,by simp,.nil _⟩
  | cons box bs ih=>
    have hb:=h box (by simp)
    obtain ⟨n,hn,h1⟩:=oneTrial w D box tail residual (queueWire bs) weights requests hb
    rw [hb.2.1] at hn
    obtain ⟨m,hm,h2⟩:=ih (emission w D box residual tail weights requests) (fun b hb=>h b (by simp [hb]))
    refine ⟨n+m,?_,ticks_join h1 h2⟩
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

set_option linter.unusedSimpArgs false in
theorem nextEnd (tail:List Bool) (static:TrialEvaluate.Field→List Bool) :
    TM2.step machine (cfg (some .next) none [] tail static [false])=
      some (cfg (some .done) (some false) [] tail static []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem encoded_list (w D:ℕ) (boxes:List (List Bool)) (tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀box∈boxes,Valid w D box residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    ∃ n≤boxes.length*oneClock w D weights.length residual weights requests+2,
      Ticks (TM2.step machine) n (cfg (some .next) none [] tail static (queueWire boxes))
        (cfg none (some false) [] (finalStream w D boxes residual tail weights requests) static []) := by
  intro static
  obtain ⟨n,hn,h1⟩:=allTrials w D boxes tail residual weights requests h
  have h2:=ticks_one (nextEnd (finalStream w D boxes residual tail weights requests) static)
  have h3:TM2.step machine (cfg (some .done) (some false) [] (finalStream w D boxes residual tail weights requests) static [])=
      some (cfg none (some false) [] (finalStream w D boxes residual tail weights requests) static []) := rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  omega


theorem queueWire_length (boxes:List (List Bool)) (K:ℕ) (h:∀b∈boxes,b.length=K) :
    (queueWire boxes).length=boxes.length*(2*K+2)+1 := by
  induction boxes with
  | nil=>simp [queueWire]
  | cons b bs ih=>
    have hb:=h b (by simp)
    have ht:=ih (fun b hb=>h b (by simp [hb]))
    simp [queueWire,FieldParse.wire,hb,Nat.add_mul,List.length_append,ht]
    omega

def size (w K C I W count T:ℕ):ℕ:=count*(2*K+2)+1+C+I+W+3*w+T

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (w D:ℕ) (boxes:List (List Bool)) (tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀b∈boxes,b.length=weights.length) :
    Bounded (cfg (some .next) none [] tail (TrialEvaluate.staticWords w D weights requests residual) (queueWire boxes)).stk
      (size w weights.length residual.length (Recount.recountWire requests).length (WeightScan.rawWeights w weights).length boxes.length tail.length) := by
  intro k
  cases k with
  | queue=>simp [cfg,owners,size,queueWire_length boxes weights.length h];omega
  | child b=>cases b with
    | static f=>cases f <;> simp [cfg,owners,TrialEvaluate.initialOwners,TrialEvaluate.staticWords,size,bits_length,List.length_reverse] <;> omega
    | build b=>cases b <;> simp [cfg,owners,TrialEvaluate.initialOwners,size]
    | _=>simp [cfg,owners,TrialEvaluate.initialOwners]
  | _=>simp [cfg,owners]

def limit (w K C I W count:ℕ):ℕ:=count*(1+4*K+4+TrialEvaluate.limit w K C I W)+2

def ordinaryClock (w K C I W count T:ℕ):ℕ:=
  let n:=limit w K C I W count
  n*(1+4*(2*(size w K C I W count T+4*n)+3))

theorem encoded_list_one_tape (w D:ℕ) (boxes:List (List Bool)) (tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (hres:requests.length=residual.length)
    (h:∀box∈boxes,Valid w D box residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights w weights).length
    ∃ z:TapeCfg Alphabet Phase Register,∃t≤ordinaryClock w weights.length residual.length I W boxes.length tail.length,
      TrCfg (cfg none (some false) [] (finalStream w D boxes residual tail weights requests) static []) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (size w weights.length residual.length I W boxes.length tail.length)
        (cfg (some .next) none [] tail static (queueWire boxes))) z := by
  intro static I W
  obtain ⟨n,hn,ht⟩:=encoded_list w D boxes tail residual weights requests h
  have hb:=input_bound w D boxes tail residual weights requests (fun b hb=>(h b hb).2.1)
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 4 hb stack_calls
  have hp:oneClock w D weights.length residual weights requests≤1+4*weights.length+4+TrialEvaluate.limit w weights.length residual.length I W:=by
    unfold oneClock
    exact Nat.add_le_add_left (TrialEvaluate.clock_le w D weights.length weights requests residual hres) _
  have hN:n≤limit w weights.length residual.length I W boxes.length:=hn.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) 2)
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  dsimp [I,W]
  change n≤limit w weights.length residual.length (Recount.recountWire requests).length (WeightScan.rawWeights w weights).length boxes.length at hN
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.TrialList
