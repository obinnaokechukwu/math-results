module
public import SharpSparseBases.AlgorithmMachinePenaltyEval
public import SharpSparseBases.AlgorithmMachineDescriptorWeightSelect
public import SharpSparseBases.AlgorithmMachineStackPrefixLink
import Mathlib.Tactic

/-! Shared-owner actual penalty evaluation then physical signed weight
selection. The seven unary rank words alias the descriptor context,
the original y-major table remains one physical owner, and the
selected magnitude is copied into the real writer context slot 18.
The resulting sign is finite terminal control. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorDynamicWeight
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | context (i:Fin 20) | pchild (b:CellMarkPenalty.Bank) | pwork | mag (o:DescriptorWeight.Owner) | wwork
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | penalty (p:PenaltyEval.Phase) | weight (p:DescriptorWeightSelect.Phase) | done (sign:Bool)
deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def sourceMap (i:Fin 8):Fin 20:=![0,4,2,9,3,10,7,8] i
theorem sourceMap_inj:Function.Injective sourceMap:=by
  intro a b h;fin_cases a <;> fin_cases b <;> simp_all [sourceMap]
theorem sourceMap_ne (i:Fin 8):sourceMap i≠18:=by fin_cases i <;> decide
def pslot:PenaltyEval.Bank→Bank
  | .child b=>.pchild b | .source i=>.context (sourceMap i) | .work=>.pwork
def playout:Layout PenaltyEval.Alphabet Alphabet:=
  ⟨⟨pslot,by
    intro a b h
    cases a <;> cases b <;> simp_all [pslot]
    exact sourceMap_inj h⟩,fun _=>Equiv.refl Bool⟩
def wslot:DescriptorWeightSelect.Bank→Bank
  | .mag o=>.mag o | .out=>.context 18 | .work=>.wwork
def wlayout:Layout DescriptorWeightSelect.Alphabet Alphabet:=
  ⟨⟨wslot,by intro a b h;cases a <;> cases b <;> simp_all [wslot]⟩,fun _=>Equiv.refl Bool⟩
def pstart:PenaltyEval.Phase:=.setup (.run (LocalRouteCopy.firstPhase PenaltyContext.K))
noncomputable def machine (nz jp jnz:Bool):Phase→Stmt
  | .penalty (.done f)=>.load (fun _=>some f) (.goto fun _=>.weight (.choose .penalty nz jp jnz))
  | .penalty p=>relocate playout Phase.penalty (fun _=>.done false) (PenaltyEval.machine p)
  | .weight (.done s)=>.goto fun _=>.done s
  | .weight p=>relocate wlayout Phase.weight (fun _=>.done false) (DescriptorWeightSelect.machine p)
  | .done _=>.halt
def owners (ctx:Fin 20→List Bool) (data:List Bool) (weights:DescriptorWeight.Owner→List Bool):Bank→List Bool
  | .context q=>ctx q | .pchild b=>PenaltyContext.persistent data b | .mag o=>weights o | _=>[]
def cfg (p:Phase) (r:Register) (ctx:Fin 20→List Bool) (data:List Bool) (weights:DescriptorWeight.Owner→List Bool):Cfg:=
  ⟨some p,r,owners ctx data weights⟩
def pterminal:PenaltyEval.Phase→Prop | .done _=>True | _=>False
def wterminal:DescriptorWeightSelect.Phase→Prop | .done _=>True | _=>False
theorem penalty_run (nz jp jnz:Bool) (ctx:Fin 20→List Bool) (data:List Bool) (weights:DescriptorWeight.Owner→List Bool)
    (x N a C d i j:ℕ) (flag:Bool) (n:ℕ)
    (hctx:∀ q,ctx (sourceMap q)=PenaltyContext.src x N a C d i j q)
    (h:Ticks (TM2.step PenaltyEval.machine) n
      (PenaltyEval.cfg pstart none (PenaltyContext.persistent data) (PenaltyContext.src x N a C d i j))
      (PenaltyEval.cfg (.done flag) none (PenaltyContext.persistent data) (PenaltyContext.src x N a C d i j))):
    Ticks (TM2.step (machine nz jp jnz)) (n+1)
      (cfg (.penalty pstart) none ctx data weights)
      (cfg (.weight (.choose .penalty nz jp jnz)) (some flag) ctx data weights):=by
  have hrel:Related playout Phase.penalty (fun _=>.done false)
      (PenaltyEval.cfg pstart none (PenaltyContext.persistent data) (PenaltyContext.src x N a C d i j))
      (cfg (.penalty pstart) none ctx data weights):=by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b with
    | child b=>simp [project,playout,pslot,cfg,owners,PenaltyEval.cfg,FiniteFanout.owners]
    | source q=>simp [project,playout,pslot,cfg,owners,PenaltyEval.cfg,FiniteFanout.owners,hctx q]
    | work=>simp [project,playout,pslot,cfg,owners,PenaltyEval.cfg,FiniteFanout.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_active_prefix playout Phase.penalty (fun _=>.done false)
    PenaltyEval.machine (machine nz jp jnz) pterminal (by intro q h;cases q <;> simp_all [pterminal,PenaltyEval.machine])
    (by intro q h;cases q <;> first | rfl | exact False.elim (h trivial)) h rfl hrel
  have he:z=cfg (.penalty (.done flag)) none ctx data weights:=by
    obtain ⟨hl,hv,hp⟩:=hr
    cases z with
    | mk l v s=>
      change l=some (.penalty (.done flag)) at hl;change v=none at hv
      subst l;subst v
      have E:s=owners ctx data weights:=by
        funext b
        have get (q:PenaltyEval.Bank):s (pslot q)=FiniteFanout.owners (PenaltyContext.persistent data) (PenaltyContext.src x N a C d i j) q:=by
          have H:=congrFun hp q;change (s (pslot q)).map id=_ at H;simpa [PenaltyEval.cfg] using H
        cases b with
        | pchild b=>exact get (.child b)
        | pwork=>exact get .work
        | mag o=>apply hf;intro q;cases q <;> simp [playout,pslot]
        | wwork=>apply hf;intro q;cases q <;> simp [playout,pslot]
        | context q=>
          by_cases hq:∃ i:Fin 8,q=sourceMap i
          · obtain ⟨i,rfl⟩:=hq
            exact (get (.source i)).trans (hctx i).symm
          · apply hf;intro b;cases b <;> simp_all [playout,pslot]
      rw [E];rfl
  rw [he] at hz
  have ht:TM2.step (machine nz jp jnz) (cfg (.penalty (.done flag)) none ctx data weights)=
      some (cfg (.weight (.choose .penalty nz jp jnz)) (some flag) ctx data weights):=rfl
  exact ticks_join hz (ticks_one ht)
theorem weight_run (nz jp jnz flag:Bool) (ctx:Fin 20→List Bool) (data:List Bool) (weights:DescriptorWeight.Owner→List Bool)
    (hctx:ctx 18=[]):
    let m:=weights (DescriptorWeight.pick .penalty flag)
    let s:=DescriptorWeight.sign .penalty flag nz jp jnz
    Ticks (TM2.step (machine nz jp jnz)) (2*m.length+5)
      (cfg (.weight (.choose .penalty nz jp jnz)) (some flag) ctx data weights)
      (cfg (.done s) none (Function.update ctx 18 m) data weights):=by
  intro m s
  have h:=DescriptorWeightSelect.encoded .penalty flag nz jp jnz weights
  have hrel:Related wlayout Phase.weight (fun _=>.done false)
      (DescriptorWeightSelect.cfg (.choose .penalty nz jp jnz) (some flag) weights [])
      (cfg (.weight (.choose .penalty nz jp jnz)) (some flag) ctx data weights):=by
    refine ⟨rfl,rfl,?_⟩
    funext b;cases b <;> simp [project,wlayout,wslot,cfg,owners,DescriptorWeightSelect.cfg,DescriptorWeightSelect.owners,hctx]
  obtain ⟨z,hz,hr,hf⟩:=relocate_active_prefix wlayout Phase.weight (fun _=>.done false)
    DescriptorWeightSelect.machine (machine nz jp jnz) wterminal (by intro q h;cases q <;> simp_all [wterminal,DescriptorWeightSelect.machine])
    (by intro q h;cases q <;> first | rfl | exact False.elim (h trivial)) h rfl hrel
  have he:z=cfg (.weight (.done s)) none (Function.update ctx 18 m) data weights:=by
    obtain ⟨hl,hv,hp⟩:=hr
    cases z with
    | mk l v stk=>
      change l=some (.weight (.done s)) at hl;change v=none at hv
      subst l;subst v
      have E:stk=owners (Function.update ctx 18 m) data weights:=by
        funext b
        have get (q:DescriptorWeightSelect.Bank):stk (wslot q)=DescriptorWeightSelect.owners weights m q:=by
          have H:=congrFun hp q;change (stk (wslot q)).map id=_ at H;simpa [DescriptorWeightSelect.cfg,m] using H
        cases b with
        | mag o=>exact get (.mag o)
        | wwork=>exact get .work
        | pchild b=>apply hf;intro q;cases q <;> simp [wlayout,wslot]
        | pwork=>apply hf;intro q;cases q <;> simp [wlayout,wslot]
        | context q=>
          by_cases hq:q=18
          · subst q;change stk (.context 18)=Function.update ctx 18 m 18;rw [Function.update_self];exact get .out
          · rw [show owners (Function.update ctx 18 m) data weights (.context q)=ctx q by simp [owners,Function.update_of_ne hq]]
            apply hf;intro b;cases b <;> simp_all [wlayout,wslot]
      rw [E];rfl
  rw [he] at hz
  have ht:TM2.step (machine nz jp jnz) (cfg (.weight (.done s)) none (Function.update ctx 18 m) data weights)=
      some (cfg (.done s) none (Function.update ctx 18 m) data weights):=rfl
  change Ticks (TM2.step (machine nz jp jnz)) (2*m.length+4) _ _ at hz
  have h:=ticks_join hz (ticks_one ht)
  exact h

theorem encoded_source {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)) (x:Fin R) (a d:Fin N) (i j U w common:ℕ) (J:ℤ)
    (ctx:Fin 20→List Bool)
    (hctx:∀ q,ctx (sourceMap q)=PenaltyContext.src x.val N a.val C d.val i j q) (hnum:ctx 18=[])
    (hU:∀ b,(FiniteFanout.owners (CellMarkPenalty.output x.val N a.val d.val C (CellMarkPenalty.table marks)
      (decide (i<j ∧ ¬Disjoint (marks x a) (marks x d)))).stk
      (PenaltyContext.src x.val N a.val C d.val i j) b).length≤U):
    let weights:=fun o=>(bits w (DescriptorWeight.mag common J o)).reverse
    let data:=CellMarkPenalty.table marks
    let flag:=decide (i<j ∧ ¬Disjoint (marks x a) (marks x d))
    let m:=DescriptorWeight.weight .penalty flag common J
    let price:=LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i j)+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i+j+2*C+6+PenaltyContext.K*(U+1)+3+1+2*w+5
    ∃ n≤price,Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)))) n
      (cfg (.penalty pstart) none ctx data weights)
      (cfg (.done (decide (0≤m))) none (Function.update ctx 18 (bits w m.natAbs).reverse) data weights):=by
  intro weights data flag m price
  obtain ⟨n,hn,h⟩:=PenaltyEval.encoded_source marks x a d i j U hU
  have h₁:=penalty_run (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) ctx data weights x.val N a.val C d.val i j flag n hctx h
  have h₂:=weight_run (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) flag ctx data weights hnum
  dsimp only at h₂
  have hs:=DescriptorWeight.sign_exact .penalty flag common J
  have hm:weights (DescriptorWeight.pick .penalty flag)=(bits w m.natAbs).reverse:=DescriptorWeight.physical_word w .penalty flag common J
  rw [hs,hm] at h₂
  have hlen:((bits w m.natAbs).reverse).length=w:=by simp [bits_length]
  rw [hlen] at h₂
  refine ⟨n+1+(2*w+5),?_,ticks_join h₁ h₂⟩
  change n≤LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i j)+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i+j+2*C+6+PenaltyContext.K*(U+1)+3 at hn
  unfold price;omega
end SharpSparseBases.Algorithm.Binary.DescriptorDynamicWeight
