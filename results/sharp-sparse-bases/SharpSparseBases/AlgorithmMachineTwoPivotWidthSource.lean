module
public import SharpSparseBases.AlgorithmMachineUnaryHornerCircuitBound
public import SharpSparseBases.AlgorithmMachineAxisCompactWidth

/-! Direct unit-cost pivot word width from actual original unary N,r.
X=N+r, and for the fixed unit-cost source S=0 the exact sufficient
width is X²+5X+21. Actual finite Horner arithmetic writes both words;
the three small literal constant seeds are pushed by finite control. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPivotWidthSource
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=UnaryHornerCircuit.Bank 8
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | seed (k:Fin 27) | circuit (p:UnaryHornerCircuit.Phase 3) | done deriving DecidableEq,Fintype,Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def gates:Fin 3→UnaryHornerCircuit.Gate 8:=![⟨![0,3,4],5⟩,⟨![1,5,2],6⟩,⟨![5,5,6],7⟩]
def X (N r:ℕ):ℕ:=N+r
def width (N r:ℕ):ℕ:=AxisCompactWidth.pivotWidth 0 0 (X N r)
theorem width_eq (N r:ℕ):width N r=X N r*X N r+5*X N r+21:=by
  unfold width AxisCompactWidth.pivotWidth AxisSelectedWeight.sourceWidth
  omega
def seedVals (N r k:ℕ):Fin 8→ℕ:=![min k 1,min (k-1) 5,min (k-6) 21,N,r,0,0,0]
def seedSlot (k:Fin 27):Bank:=.source (if k.val<1 then 0 else if k.val<6 then 1 else 2)
def entry (k:ℕ):Phase:=if h:k<27 then .seed ⟨k,h⟩ else .circuit (UnaryHornerCircuit.entry 0)
def circuitLayout:Layout (@UnaryHornerCircuit.Alphabet 8) Alphabet:=
  ⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .seed k=>.push (seedSlot k) (fun _=>false) (.goto fun _=>entry (k.val+1))
  | .circuit p=>relocate circuitLayout Phase.circuit (fun _=>.done) (UnaryHornerCircuit.machine gates p)
  | .done=>.halt
def cfg (p:Option Phase) (v:Fin 8→ℕ):Cfg:=⟨p,none,(UnaryHornerCircuit.cfg (L:=3) none v).stk⟩
set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedSimpArgs false in
theorem seed_step (N r:ℕ) (k:Fin 27):
    TM2.step machine (cfg (some (.seed k)) (seedVals N r k.val))=
      some (cfg (some (entry (k.val+1))) (seedVals N r (k.val+1))):=by
  fin_cases k <;> simp [TM2.step,TM2.stepAux,machine,cfg,UnaryHornerCircuit.cfg,FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,seedSlot,seedVals,Function.update]
  all_goals funext j;cases j with
  | source i=>fin_cases i <;> rfl
  | _=>rfl
theorem seed_run (N r k:ℕ) (hk:k≤27):
    Ticks (TM2.step machine) (27-k) (cfg (some (entry k)) (seedVals N r k))
      (cfg (some (.circuit (UnaryHornerCircuit.entry 0))) (seedVals N r 27)):=by
  by_cases h:k=27
  · subst k;exact .nil _
  · have hlt:k<27:=by omega
    have h1:=seed_step N r ⟨k,hlt⟩
    have h2:=seed_run N r (k+1) (by omega)
    have hh:=Ticks.cons h1 h2
    rw [show 27-k=(27-(k+1))+1 by omega]
    simpa [entry,hlt] using hh
termination_by 27-k
decreasing_by omega
def stageVals (N r:ℕ) (i:Fin 4):Fin 8→ℕ:=
  ![![1,5,21,N,r,0,0,0],![1,5,21,N,r,X N r,0,0],
    ![1,5,21,N,r,X N r,5*X N r+21,0],![1,5,21,N,r,X N r,5*X N r+21,width N r]] i
theorem stage_step (N r:ℕ) (i:Fin 3):
    UnaryHornerCircuit.update (gates i) (stageVals N r i.castSucc)=stageVals N r i.succ:=by
  funext j
  fin_cases i <;> fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,stageVals,X,width_eq,Function.update,Fin.ext_iff,Nat.add_assoc]
theorem final_values (N r:ℕ):
    UnaryHornerCircuit.evalFrom gates 0 (seedVals N r 27)=stageVals N r 3:=by
  have e:seedVals N r 27=stageVals N r 0:=by funext j;fin_cases j <;> rfl
  rw [e]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide : 0<3)]
  change UnaryHornerCircuit.evalFrom gates 1 (UnaryHornerCircuit.update (gates 0) (stageVals N r 0))=_
  rw [show UnaryHornerCircuit.update (gates 0) (stageVals N r 0)=stageVals N r 1 from stage_step N r 0]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide : 1<3)]
  change UnaryHornerCircuit.evalFrom gates 2 (UnaryHornerCircuit.update (gates 1) (stageVals N r 1))=_
  rw [show UnaryHornerCircuit.update (gates 1) (stageVals N r 1)=stageVals N r 2 from stage_step N r 1]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide : 2<3)]
  change UnaryHornerCircuit.evalFrom gates 3 (UnaryHornerCircuit.update (gates 2) (stageVals N r 2))=_
  rw [show UnaryHornerCircuit.update (gates 2) (stageVals N r 2)=stageVals N r 3 from stage_step N r 2]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_right (by decide : ¬3<3)]
theorem fresh (N r:ℕ):UnaryHornerCircuit.freshFrom gates 0 (seedVals N r 27):=by
  intro i _;fin_cases i <;> rfl
theorem dst_inj:Function.Injective (fun j=>(gates j).dst):=by
  intro i j h;fin_cases i <;> fin_cases j <;> first | rfl | cases h
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | circuit p=>cases p with
    | gate i p=>
      rw [machine,relocate_calls,UnaryHornerCircuit.machine,relocate_calls]
      cases p with
      | copy p=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
      | «calc» p=>rw [UnaryHornerGate.machine,relocate_calls];exact (LocalUnaryAddress.stack_calls p).trans (by decide)
      | drain p=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
      | done=>simp [UnaryHornerGate.machine,stackCalls]
    | done=>decide
  | seed k=>simp [machine,stackCalls]
  | done=>decide
def input (N r:ℕ):Cfg:=cfg (some (entry 0)) (seedVals N r 0)
def output (N r:ℕ):Cfg:=cfg none (stageVals N r 3)
theorem actual (N r:ℕ):
    Ticks (TM2.step machine) (27+UnaryHornerCircuit.priceFrom gates 0 (seedVals N r 27)+1) (input N r) (output N r):=by
  have h1:=seed_run N r 0 (by decide)
  have h2:=UnaryHornerCircuit.encoded_from gates 0 (seedVals N r 27) (fresh N r) dst_inj
  rw [final_values] at h2
  have hr:Related circuitLayout Phase.circuit (fun _=>.done)
      (UnaryHornerCircuit.cfg (some (UnaryHornerCircuit.entry 0)) (seedVals N r 27))
      (cfg (some (.circuit (UnaryHornerCircuit.entry 0))) (seedVals N r 27)):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (((UnaryHornerCircuit.cfg (L:=3) none (seedVals N r 27)).stk j).map id)=((UnaryHornerCircuit.cfg (L:=3) none (seedVals N r 27)).stk j);simp
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next circuitLayout Phase.circuit (fun _=>.done) (UnaryHornerCircuit.machine gates) machine (fun _=>rfl) h2 hr
  have e:z=(output N r).stk:=by
    funext j;have h:=congrFun hp j
    change (z j).map id=(output N r).stk j at h
    simpa using h
  subst z
  exact ticks_join (ticks_join h1 hz) (ticks_one rfl)
theorem output_width (N r:ℕ):(output N r).stk (.source 7)=List.replicate (width N r) false:=by rfl
theorem output_X (N r:ℕ):(output N r).stk (.source 5)=List.replicate (X N r) false:=by rfl
theorem fits (N r:ℕ):X N r<2^(width N r):=by
  have h:X N r≤width N r:=by rw [width_eq];omega
  exact h.trans_lt Nat.lt_two_pow_self
end SharpSparseBases.Algorithm.Binary.TwoPivotWidthSource
