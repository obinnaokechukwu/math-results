module
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptSource
public import SharpSparseBases.AlgorithmMachinePivotAttemptDecode
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open Turing StackLinker CountedStackCompiler ConditionalTM2
open PivotRawAttemptRoute PivotRawAttemptMachine
abbrev DecodeBank (d:ℕ):=PivotAttemptDecode.Bank (d+2)
inductive Bank (d:ℕ) | static (b:RawBank d) | decode (b:DecodeBank d) | attempt (b:PivotRawAttemptMachine.Bank d) | copyWork | moveWork
deriving DecidableEq,Repr,Fintype
instance (d:ℕ):Nonempty (RawBank d):=⟨.empty⟩
def streamKey (d:ℕ):Bank d:=.decode (.header .stream)
def queueKey (d:ℕ):Bank d:=.static .tail
def resultKey (d:ℕ):Bank d:=.attempt (PivotRawAttemptMachine.outKey d)
def keep {d:ℕ}:Bank d→Bool
 | .static .tail=>false
 | .static _=>true
 | j=>decide (j=streamKey d∨j=resultKey d)
abbrev scratchCount (d:ℕ):ℕ:=Fintype.card (FiniteDrain.Scratch (@keep d))
inductive Phase (d A Q:ℕ)
 | next | decode (p:PivotAttemptDecode.Phase (d+2)) | copy (p:FiniteFanout.Phase A)
 | attempt (p:PivotRawAttemptMachine.Control d) | drain (p:FiniteDrain.Phase Q) | move (second:Bool) (p:ReverseMove.Phase) | done
abbrev Control (d:ℕ):=Phase d (Fintype.card (RawBank d)) (scratchCount d)
abbrev Alphabet {d:ℕ} (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Store (d:ℕ):=Bank d→List Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (@Alphabet d) (Control d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (@Alphabet d) (Control d) Register
def decodeLayout (d:ℕ):Layout (@PivotAttemptDecode.Alphabet (d+2)) (@Alphabet d):=
 ⟨⟨Bank.decode,fun _ _ h=>Bank.decode.inj h⟩,fun _=>Equiv.refl Bool⟩
def route {d:ℕ}:RawBank d→Sum (RawBank d) (DecodeBank d)
 | .level=>.inr (.header (.field 0))
 | .quota=>.inr .quota
 | .rank i=>if i=lastAxis d then .inl (.rank i) else .inr (.header (.field ((if i=0 then lastAxis d else i).castSucc)))
 | j=>.inl j
noncomputable def copySlot {d:ℕ}:FiniteFanout.Bank (RawBank d) (Fintype.card (RawBank d⊕DecodeBank d))→Bank d
 | .child j=>.attempt (.raw j)
 | .source i=>Sum.elim Bank.static Bank.decode ((PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d)).symm i)
 | .work=>.copyWork
noncomputable def copyInv {d:ℕ}:Bank d→FiniteFanout.Bank (RawBank d) (Fintype.card (RawBank d⊕DecodeBank d))
 | .static j=>.source (PivotAllFanout.sourceIndex _ (.inl j))
 | .decode j=>.source (PivotAllFanout.sourceIndex _ (.inr j))
 | .attempt (.raw j)=>.child j
 | _=>.work
theorem copy_inj (d:ℕ):Function.Injective (@copySlot d):=by
 apply Function.LeftInverse.injective (g:=copyInv)
 intro j;cases j with
 | child b=>rfl
 | source i=>obtain ⟨a,rfl⟩:=(PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d)).surjective i
             cases a <;> simp [copySlot,copyInv]
 | work=>rfl
noncomputable def copyLayout (d:ℕ):Layout (@FiniteFanout.Alphabet (RawBank d) (Fintype.card (RawBank d⊕DecodeBank d))) (@Alphabet d):=
 ⟨⟨copySlot,copy_inj d⟩,fun _=>Equiv.refl Bool⟩
def attemptLayout (d:ℕ):Layout (@PivotRawAttemptMachine.Alphabet d) (@Alphabet d):=
 ⟨⟨Bank.attempt,fun _ _ h=>Bank.attempt.inj h⟩,fun _=>Equiv.refl Bool⟩
def drainLayout (d:ℕ):Layout (@Alphabet d) (@Alphabet d):=⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
def moveSlot {d:ℕ} (second:Bool):ReverseMove.Bank→Bank d
 | .word=>if second then .moveWork else resultKey d
 | .out=>if second then queueKey d else .moveWork
def moveLayout {d:ℕ} (second:Bool):Layout ReverseMove.Alphabet (@Alphabet d):=
 ⟨⟨moveSlot second,by intro a b h;cases a <;> cases b <;> cases second <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {d:ℕ}:Control d→Stmt d
 | .next=>.peek (streamKey d) (fun _ b=>b) (.branch (·=some true)
    (.load (fun _=>none) (.goto fun _=>.decode .next)) (.goto fun _=>.done))
 | .decode p=>relocate (decodeLayout d) Phase.decode (fun _=>.copy (.run (LocalRouteCopy.firstPhase (Fintype.card (RawBank d))))) (PivotAttemptDecode.machine p)
 | .copy p=>relocate (copyLayout d) Phase.copy (fun _=>.attempt (.prefill (.run (LocalRouteCopy.firstPhase (Fintype.card (AtomBank d)))))) (PivotAllFanout.machine (@route d) p)
 | .attempt p=>relocate (attemptLayout d) Phase.attempt (fun _=>.drain (FiniteDrain.start (scratchCount d))) (PivotRawAttemptMachine.machine p)
 | .drain p=>relocate (drainLayout d) Phase.drain (fun _=>.move false .move) (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d)) p)
 | .move b p=>relocate (moveLayout b) (Phase.move b) (fun _=>if b then .next else .move true .move) (ReverseMove.machine p)
 | .done=>.load (fun _=>none) .halt
def cfg {d:ℕ} (q:Option (Control d)) (v:Register) (s:Store d):Cfg d:=⟨q,v,s⟩
def state {d:ℕ} (static:RawBank d→List Bool) (params:List Bool):Store d
 | .static j=>static j
 | .decode (.header .stream)=>params
 | _=>[]
def input {d:ℕ} (static:RawBank d→List Bool) (params:List Bool):Cfg d:=cfg (some .next) none (state static params)
def protectedWords {d:ℕ} (raw:RawBank d→List Bool):RawBank d→List Bool
 | .rank _|.level|.quota=>[]
 | j=>raw j
theorem stack_calls {d:ℕ} (p:Control d):stackCalls (machine p)≤4:=by
 cases p with
 | decode p=>rw [machine,relocate_calls];exact (PivotAttemptDecode.stack_calls p).trans (by decide)
 | copy p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
 | attempt p=>rw [machine,relocate_calls];exact PivotRawAttemptMachine.stack_calls p
 | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
 | move b p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
 | _=>simp [machine,stackCalls]
theorem childRun {d:ℕ} {J P:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) (@Alphabet d))
 (tag:P→Control d) (finish:Register→Control d) (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
 (code:∀p,machine (tag p)=relocate e tag finish (child p))
 {n:ℕ} {p:P} {q r:Register} {a b:J→List Bool} {s:Store d}
 (h:Ticks (TM2.step child) n ⟨some p,q,a⟩ ⟨none,r,b⟩)
 (hsym:∀j,e.symbols j=Equiv.refl Bool) (ha:∀j,s (e.slot j)=a j):
 ∃u,Ticks (TM2.step machine) n (cfg (some (tag p)) q s) (cfg (some (finish r)) r u) ∧
    (∀j,u (e.slot j)=b j) ∧ (∀j,(∀k,j≠e.slot k)→u j=s j):=by
 have hrel:Related e tag finish (⟨some p,q,a⟩:TM2.Cfg (fun _:J=>Bool) P Register) (cfg (some (tag p)) q s):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change (s (e.slot j)).map (e.symbols j).symm=a j
   rw [ha,hsym];simp
 obtain ⟨u,hu,hp,hf⟩:=halt_to_next e tag finish child machine code h hrel
 refine ⟨u,hu,?_,hf⟩;intro j;have H:=congrFun hp j
 change List.map (e.symbols j).symm _=_ at H
 rw [hsym] at H;simpa using H


def decoded {d:ℕ} (x:Fin (d+3)→ℕ) (tail:List Bool):DecodeBank d→List Bool:=
 PivotAttemptDecode.owners tail (PivotAttemptDecode.finalFields x) (List.replicate (x (Fin.last (d+2))+1) true)
def decodePrice {d:ℕ} (x:Fin (d+3)→ℕ):ℕ:=
 RawHeader.costFrom (PivotAttemptDecode.positiveFields x) 0+2+(d+2)+(x (Fin.last (d+2))+3)
noncomputable def cyclePrice {d:ℕ} (static:RawBank d→List Bool) (x:Fin (d+3)→ℕ) (suffix:List Bool)
 (t U outLength:ℕ):ℕ:=
 let n:=1+decodePrice x+PivotAllFanout.price (@route d) (Sum.elim static (decoded x suffix))+t
 n+(Fintype.card (Bank d)*(U+n*4+1)+1)+2*(outLength+2)
theorem encoded_step {d:ℕ} (static raw:RawBank d→List Bool) (x:Fin (d+3)→ℕ) (suffix:List Bool)
 (hRoute:∀j,Sum.elim static (decoded x suffix) (route j)=raw j)
 (t U:ℕ) (hU:∀j,(state static (PivotParameterOrder.keyRecord (List.ofFn x)++suffix) j).length≤U)
 (z:PivotRawAttemptMachine.Cfg d)
 (h:Ticks (TM2.step (@PivotRawAttemptMachine.machine d)) t (PivotRawAttemptMachine.start raw) z)
 (hl:z.l=none) (hv:z.var=none):
 ∃n≤cyclePrice static x suffix t U (z.stk (PivotRawAttemptMachine.outKey d)).length,
 Ticks (TM2.step machine) n
   (input static (PivotParameterOrder.keyRecord (List.ofFn x)++suffix))
   (input (Function.update static .tail (z.stk (PivotRawAttemptMachine.outKey d))) suffix):=by
 let params:=PivotParameterOrder.keyRecord (List.ofFn x)++suffix
 let start:=state static params
 have h0:TM2.step machine (input static params)=some (cfg (some (.decode .next)) none start):=by
   rfl
 have h1:=PivotAttemptDecode.encoded_attempt x suffix
 have hrel1:∀j,start ((decodeLayout d).slot j)=(PivotAttemptDecode.cfg (some .next) none params (fun _=>[]) []).stk j:=by
   intro j;cases j with
   | header j=>cases j <;> rfl
   | quota=>rfl
 obtain ⟨a1,r1,p1,f1⟩:=childRun (decodeLayout d) Phase.decode (fun _=>.copy (.run (LocalRouteCopy.firstPhase (Fintype.card (RawBank d)))))
    PivotAttemptDecode.machine (fun _=>rfl) h1 (fun _=>rfl) hrel1
 let combined:=Sum.elim static (decoded x suffix)
 have h2:=PivotAllFanout.encoded (@route d) combined
 have hrel2:∀j,a1 ((copyLayout d).slot j)=(FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (Fintype.card (RawBank d))))) none (fun _=>[]) (PivotAllFanout.wordsIndex combined)).stk j:=by
   intro j;cases j with
   | child j=>exact f1 _ (by intro k e;cases e)
   | work=>exact f1 _ (by intro k e;cases e)
   | source i=>
     let k:RawBank d⊕DecodeBank d:=(PivotAllFanout.sourceIndex _).symm i
     change a1 (Sum.elim Bank.static Bank.decode k)=combined k
     cases k with
     | inl j=>exact f1 _ (by intro k e;cases e)
     | inr j=>exact p1 j
 obtain ⟨a2,r2,p2,f2⟩:=childRun (copyLayout d) Phase.copy (fun _=>.attempt (.prefill (.run (LocalRouteCopy.firstPhase (Fintype.card (AtomBank d)))))) (PivotAllFanout.machine (@route d)) (fun _=>rfl) h2 (fun _=>rfl) hrel2
 have hrel3:∀j,a2 ((attemptLayout d).slot j)=(PivotRawAttemptMachine.start raw).stk j:=by
   intro j;cases j with
   | raw j=>exact (p2 (.child j)).trans (hRoute j)
   | atom j=>exact (f2 _ (by intro k;cases k with
        | child k=>intro e;cases e
        | source i=>change _≠Sum.elim Bank.static Bank.decode ((PivotAllFanout.sourceIndex _).symm i)
                    cases ((PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d)).symm i) <;> intro e <;> cases e
        | work=>intro e;cases e)).trans (f1 _ (by intro k e;cases e))
   | prep j=>exact (f2 _ (by intro k;cases k with
        | child k=>intro e;cases e
        | source i=>change _≠Sum.elim Bank.static Bank.decode ((PivotAllFanout.sourceIndex _).symm i)
                    cases ((PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d)).symm i) <;> intro e <;> cases e
        | work=>intro e;cases e)).trans (f1 _ (by intro k e;cases e))
   | work b=>exact (f2 _ (by intro k;cases k with
        | child k=>intro e;cases e
        | source i=>change _≠Sum.elim Bank.static Bank.decode ((PivotAllFanout.sourceIndex _).symm i)
                    cases ((PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d)).symm i) <;> intro e <;> cases e
        | work=>intro e;cases e)).trans (f1 _ (by intro k e;cases e))
 rcases z with ⟨q,v,z⟩
 change q=none at hl;change v=none at hv;subst q;subst v
 obtain ⟨a3,r3,p3,f3⟩:=childRun (attemptLayout d) Phase.attempt (fun _=>.drain (FiniteDrain.start (scratchCount d)))
    PivotRawAttemptMachine.machine (fun _=>rfl) h (fun _=>rfl) hrel3
 let n0:=1+decodePrice x+PivotAllFanout.price (@route d) combined+t
 have hRun:Ticks (TM2.step machine) n0 (input static params) (cfg (some (.drain (FiniteDrain.start (scratchCount d)))) none a3):=
    ticks_join (ticks_join (ticks_join (ticks_one h0) r1) r2) r3
 have ha3S (j:RawBank d):a3 (.static j)=static j:=by
   have H:=p2 (.source (PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d) (.inl j)))
   have H':a2 (.static j)=static j:=by simpa [copySlot,copyLayout,PivotAllFanout.wordsIndex,combined,FiniteFanout.owners] using H
   exact (f3 _ (by intro k e;cases e)).trans H'
 have ha3Stream:a3 (streamKey d)=suffix:=by
   have H:=p2 (.source (PivotAllFanout.sourceIndex (RawBank d⊕DecodeBank d) (.inr (.header .stream))))
   have H':a2 (streamKey d)=suffix:=by simpa [streamKey,copySlot,copyLayout,PivotAllFanout.wordsIndex,combined,FiniteFanout.owners,decoded,PivotAttemptDecode.owners,RawHeader.owners] using H
   exact (f3 _ (by intro k e;cases e)).trans H'
 have ha3Result:a3 (resultKey d)=z (PivotRawAttemptMachine.outKey d):=p3 _
 obtain ⟨u,hu,o,hd,hld,hvd,hclear⟩:=FiniteDrain.actual_clear_after (@keep d) machine
    (input static params) (cfg (some (.drain (FiniteDrain.start (scratchCount d)))) none a3) n0 U 4 hRun hU stack_calls
 rcases o with ⟨q,v,b⟩;change q=none at hld;change v=none at hvd;subst q;subst v
 obtain ⟨a4,r4,p4,f4⟩:=childRun (drainLayout d) Phase.drain (fun _=>.move false .move)
    (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d))) (fun _=>rfl) hd (fun _=>rfl) (by intro j;rfl)
 have hCleared (j:Bank d):a4 j=if keep j then a3 j else []:=(p4 j).trans (hclear j)
 let result:=z (PivotRawAttemptMachine.outKey d)
 have h4:=ReverseMove.encoded result [] none
 have hrel4:∀j,a4 ((moveLayout false).slot j)=(ReverseMove.cfg (some .move) none result []).stk j:=by
   intro j;cases j with
   | word=>change a4 (resultKey d)=result;rw [hCleared];simpa [keep,resultKey,ha3Result,result]
   | out=>change a4 .moveWork=[];rw [hCleared];rfl
 obtain ⟨a5,r5,p5,f5⟩:=childRun (moveLayout false) (Phase.move false) (fun _=>.move true .move)
    ReverseMove.machine (fun _=>rfl) h4 (fun _=>rfl) hrel4
 have h5:=ReverseMove.encoded result.reverse [] none
 have hrel5:∀j,a5 ((moveLayout true).slot j)=(ReverseMove.cfg (some .move) none result.reverse []).stk j:=by
   intro j;cases j with
   | word=>have H:=p5 .out;change a5 .moveWork=_ at H;change a5 .moveWork=result.reverse;simpa [ReverseMove.owners] using H
   | out=>change a5 (queueKey d)=[];rw [f5 _ (by intro k;cases k <;> intro e <;> cases e),hCleared];rfl
 obtain ⟨a6,r6,p6,f6⟩:=childRun (moveLayout true) (Phase.move true) (fun _=>.next)
    ReverseMove.machine (fun _=>rfl) h5 (fun _=>rfl) hrel5
 have he:a6=state (Function.update static .tail result) suffix:=by
   funext j
   by_cases hq:j=queueKey d
   · subst j;have H:=p6 .out;change a6 (queueKey d)=_ at H;simpa [state,queueKey,Function.update,ReverseMove.owners] using H
   · by_cases hm:j=.moveWork
     · subst j;exact p6 .word
     · have h6:=f6 j (by intro k;cases k <;> first | exact hm | exact hq)
       by_cases hr:j=resultKey d
       · subst j
         rw [h6];exact p5 .word
       · have h5:=f5 j (by intro k;cases k <;> first | exact hr | exact hm)
         rw [h6,h5,hCleared]
         cases j with
         | static j=>
           have hj:j≠Raw.tail:=fun h=>hq (congrArg Bank.static h)
           simp [keep,state,Function.update,hj,ha3S]
         | decode j=>cases j with
           | header j=>cases j with | stream=>exact ha3Stream | _=>simp [keep,state,streamKey,resultKey]
           | quota=>rfl
         | attempt j=>simp [keep,state,streamKey,resultKey,show j≠PivotRawAttemptMachine.outKey d from fun h=>hr (congrArg Bank.attempt h)]
         | _=>rfl
 rw [he] at r6
 have H:=ticks_join (ticks_join (ticks_join hRun r4) r5) r6
 refine ⟨_,?_,H⟩
 change n0+u+(result.length+2)+(result.reverse.length+2)≤n0+(Fintype.card (Bank d)*(U+n0*4+1)+1)+2*(result.length+2)
 simp only [List.length_reverse]
 omega
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
