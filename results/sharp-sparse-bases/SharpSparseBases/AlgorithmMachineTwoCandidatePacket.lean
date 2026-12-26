module
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineRawArgmaxLayout

/-! Prepend the actual generated score-job stream and its genuine unary
candidate rank to the raw argmax packet stream. The candidate marker
and alternating marked token field are physically emitted. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCandidatePacket
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | jobs | rank | work | out deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:CompactCopy.Phase) | seed | token | marker | done deriving DecidableEq,Repr,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def slot:CompactCopy.Bank→Bank | .source=>.jobs | .work=>.work | .out=>.out
def layout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨slot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy p=>relocate layout Phase.copy (fun _=>.seed) (CompactCopy.machine p)
  | .seed=>.push .out (fun _=>false) (.goto fun _=>.token)
  | .token=>.pop .rank (fun _ v=>v) (.branch Option.isSome
      (.push .out (fun v=>v.getD false) (.push .out (fun _=>true) (.goto fun _=>.token)))
      (.goto fun _=>.marker))
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt
def owners (jobs rank out:List Bool):Bank→List Bool
  | .jobs=>jobs | .rank=>rank | .out=>out | .work=>[]
def cfg (p:Phase) (r:Reg) (jobs rank out:List Bool):Cfg:=⟨some p,r,owners jobs rank out⟩
def tokenWord (i:ℕ):List Bool:=List.replicate i false
def input (jobs:List Bool) (i:ℕ) (out:List Bool):Cfg:=cfg (.copy .take) none jobs (tokenWord i) out
def output (jobs:List Bool) (i:ℕ) (out:List Bool):Cfg :=
  ⟨none,none,owners jobs [] (true::(CoeffLoad.bitField (tokenWord i)++jobs++out))⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | _=>decide
theorem copy_run (jobs rank out:List Bool):
    Ticks (TM2.step machine) (2*jobs.length+3) (cfg (.copy .take) none jobs rank out)
      (cfg .seed none jobs rank (jobs++out)):=by
  have h:=CompactCopy.encoded_copy jobs out none
  have hr:Related layout Phase.copy (fun _=>.seed) (CompactCopy.cfg .take none jobs [] out)
      (cfg (.copy .take) none jobs rank out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,layout,slot,owners,cfg,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout Phase.copy (fun _=>.seed)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have hget(j:CompactCopy.Bank):u (slot j)=CompactCopy.owners jobs [] (jobs++out) j:=by
    have h:=congrFun huv j;change (u (slot j)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:u=owners jobs rank (jobs++out):=by
    funext j;cases j with
    | jobs=>exact hget .source
    | out=>exact hget .out
    | work=>exact hget .work
    | rank=>exact huf _ (by intro q;cases q <;> decide)
  subst u;exact hu
def pairs (i:ℕ):List Bool:=(List.replicate i [true,false]).flatten
theorem pairs_succ (i:ℕ):pairs (i+1)=true::false::pairs i:=by simp [pairs,List.replicate_succ]
theorem pairs_append_one (i:ℕ):pairs (i+1)=pairs i++[true,false]:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [pairs_succ (i+1),ih]
    conv_rhs => rw [←ih,pairs_succ]
    rfl
theorem token_field (i:ℕ):CoeffLoad.bitField (tokenWord i)=pairs i++[false]:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    simp [tokenWord,List.replicate_succ,CoeffLoad.bitField,pairs_succ] at *
    exact ih
set_option linter.unusedSimpArgs false in
theorem token_step (i:ℕ) (jobs out:List Bool) (r:Reg):
    TM2.step machine (cfg .token r jobs (tokenWord (i+1)) out)=
      some (cfg .token (some false) jobs (tokenWord i) (true::false::out)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,tokenWord,List.replicate_succ,Function.update]
  funext j;cases j <;> rfl
theorem token_run (i:ℕ) (jobs out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (i+1) (cfg .token r jobs (tokenWord i) out)
      (cfg .marker none jobs [] (pairs i++out)):=by
  induction i generalizing out r with
  | zero=>exact ticks_one (by simp [machine,TM2.step,TM2.stepAux,cfg,owners,tokenWord,pairs])
  | succ i ih=>
    have h:=token_step i jobs out r
    have h':=ih (true::false::out) (some false)
    have ht:=ticks_join (ticks_one h) h'
    rw [pairs_append_one]
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
theorem encoded (jobs:List Bool) (i:ℕ) (out:List Bool):
    Ticks (TM2.step machine) (2*jobs.length+i+7)
      (input jobs i out) (output jobs i out):=by
  have h₁:=copy_run jobs (tokenWord i) out
  have h₂:TM2.step machine (cfg .seed none jobs (tokenWord i) (jobs++out))=
      some (cfg .token none jobs (tokenWord i) (false::(jobs++out))):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext j;cases j <;> rfl
  have h₃:=token_run i jobs (false::(jobs++out)) none
  have h₄:TM2.step machine (cfg .marker none jobs [] (pairs i++false::(jobs++out)))=
      some (cfg .done none jobs [] (true::(pairs i++false::(jobs++out)))):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext j;cases j <;> rfl
  have h₅:TM2.step machine (cfg .done none jobs [] (true::(pairs i++false::(jobs++out))))=
      some (output jobs i out):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,output,token_field,List.append_assoc]
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) (ticks_one h₅)
  change Ticks (TM2.step machine) _ (cfg (.copy .take) none jobs (tokenWord i) out) (output jobs i out)
  convert ht using 1;omega
theorem encoded_candidate (c:RawArgmax.Candidate) (i:ℕ) (h:c.token=tokenWord i) (out:List Bool):
    let jobs:=c.jobs.flatMap RawScoreLoop.Job.wire++[false]
    Ticks (TM2.step machine) (2*jobs.length+i+7) (input jobs i out)
      ⟨none,none,owners jobs [] (c.wire++out)⟩:=by
  intro jobs
  have h':c.token.reverse=tokenWord i:=by rw [h];exact List.reverse_replicate
  simpa [jobs,output,RawArgmax.Candidate.wire,h',List.append_assoc] using encoded jobs i out
end SharpSparseBases.Algorithm.Binary.TwoCandidatePacket
