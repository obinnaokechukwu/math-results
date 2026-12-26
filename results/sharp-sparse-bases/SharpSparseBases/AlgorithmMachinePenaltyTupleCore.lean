module
public import SharpSparseBases.AlgorithmMachineDescriptorDynamicWeight
public import SharpSparseBases.AlgorithmMachineDescriptorTupleOrder
import Mathlib.Tactic

/-! One actual penalty tuple controller. Parse the original source tuple,
compute its actual overlap and rank condition from the retained y-major
table, physically select signed weight, then run the existing source
descriptor job, rank retirement and index decrement. The selected
temporary numerator is physically drained before the next tuple. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyTupleCore
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open DescriptorTupleLoad (penaltyMap penalty_inj penalty_not_index)
inductive Bank | base (b:DescriptorTupleEmit.Bank) | pchild (b:CellMarkPenalty.Bank) | pwork
  | mag (o:DescriptorWeight.Owner) | wwork deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | parse (p:DescriptorTupleLoad.Phase 5) | weight (p:DescriptorDynamicWeight.Phase)
  | job (sgn:Bool) (p:DescriptorTupleEmit.Phase 5) | clearNum | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def baseLayout:Layout DescriptorTupleEmit.Alphabet Alphabet:=
  ⟨⟨Bank.base,fun _ _ h=>Bank.base.inj h⟩,fun _=>Equiv.refl Bool⟩
def dslot:DescriptorDynamicWeight.Bank→Bank
  | .context i=>.base (some (.source i)) | .pchild b=>.pchild b | .pwork=>.pwork | .mag o=>.mag o | .wwork=>.wwork
def dlayout:Layout DescriptorDynamicWeight.Alphabet Alphabet:=
  ⟨⟨dslot,by intro a b h;cases a <;> cases b <;> simp_all [dslot]⟩,fun _=>Equiv.refl Bool⟩
def numBank:Bank:=.base (some (.source 18))
def weightStart:Phase:=.weight (.penalty DescriptorDynamicWeight.pstart)
noncomputable def machine (nz jp jnz:Bool):Phase→Stmt
  | .parse p=>relocate baseLayout Phase.parse (fun _=>weightStart) (DescriptorTupleLoad.machine penaltyMap penalty_inj p)
  | .weight (.done s)=>.goto fun _=>.job s (.emit DescriptorTupleEmit.emitStart)
  | .weight p=>relocate dlayout Phase.weight (fun _=>.done) (DescriptorDynamicWeight.machine nz jp jnz p)
  | .job s p=>relocate baseLayout (.job s) (fun _=>.clearNum) (DescriptorTupleEmit.machine penaltyMap penalty_inj .pair s p)
  | .clearNum=>.pop numBank (fun _ x=>x) (.goto fun r=>if r.isSome then .clearNum else .done)
  | .done=>.halt
def owners (base:DescriptorTupleEmit.Bank→List Bool) (data:List Bool) (weights:DescriptorWeight.Owner→List Bool):Bank→List Bool
  | .base b=>base b | .pchild b=>PenaltyContext.persistent data b | .mag o=>weights o | _=>[]
def cfg (p:Option Phase) (r:Register) (base:DescriptorTupleEmit.Bank→List Bool) (data:List Bool)
    (weights:DescriptorWeight.Owner→List Bool):Cfg:=⟨p,r,owners base data weights⟩
def terminal:DescriptorDynamicWeight.Phase→Prop | .done _=>True | _=>False
theorem parse_run (nz jp jnz:Bool) (x:Fin 5→ℕ) (s:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool) (weights:DescriptorWeight.Owner→List Bool)
    (U:ℕ) (hU:∀ i,x i≤U) (hx:∀ i,s (.source (penaltyMap i))=List.replicate (x i) false):
    ∃ n≤5*(U+2)+2,Ticks (TM2.step (machine nz jp jnz)) n
      (cfg (some (.parse (.read (UnaryTupleRead.start 5)))) none
        (DescriptorTupleLoad.owners (DescriptorTupleEmit.emptyRanks penaltyMap s) (UnaryTupleRead.wire x++tail)) data weights)
      (cfg (some weightStart) none (DescriptorTupleLoad.owners s tail) data weights):=by
  obtain ⟨n,hn,z,h,hl,hv,htail,hx',hf⟩:=DescriptorTupleLoad.encoded (by decide) penaltyMap penalty_inj x (DescriptorTupleEmit.emptyRanks penaltyMap s) tail U hU
    (DescriptorTupleEmit.emptyRanks_at penaltyMap s)
  have he:z.stk=DescriptorTupleLoad.owners s tail:=by
    funext b
    cases b with
    | none=>exact htail
    | some b=>
      by_cases h:∃ i:Fin 5,b=.source (penaltyMap i)
      · obtain ⟨i,rfl⟩:=h;exact (hx' i).trans (hx i).symm
      · have hh:∀ i,b≠.source (penaltyMap i):=fun i e=>h ⟨i,e⟩
        rw [hf b hh];simp [DescriptorTupleLoad.owners,DescriptorTupleEmit.emptyRanks,h]
  have hhalt:TM2.step (DescriptorTupleLoad.machine penaltyMap penalty_inj) z=some (DescriptorTupleLoad.cfg none s tail):=by
    cases z with
    | mk l v stk=>simp only at hl hv he;subst l;subst v;subst stk;rfl
  have hr:Related baseLayout Phase.parse (fun _=>weightStart)
      (DescriptorTupleLoad.cfg (some (.read (UnaryTupleRead.start 5))) (DescriptorTupleEmit.emptyRanks penaltyMap s) (UnaryTupleRead.wire x++tail))
      (cfg (some (.parse (.read (UnaryTupleRead.start 5)))) none
        (DescriptorTupleLoad.owners (DescriptorTupleEmit.emptyRanks penaltyMap s) (UnaryTupleRead.wire x++tail)) data weights):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (DescriptorTupleLoad.owners _ _ q).map id=_;simp [DescriptorTupleLoad.cfg]
  obtain ⟨t,ht,hp,hf'⟩:=halt_to_next baseLayout Phase.parse (fun _=>weightStart)
    (DescriptorTupleLoad.machine penaltyMap penalty_inj) (machine nz jp jnz) (fun _=>rfl) (ticks_join h (ticks_one hhalt)) hr
  have E:t=owners (DescriptorTupleLoad.owners s tail) data weights:=by
    funext q
    cases q with
    | base b=>have h:=congrFun hp b;change (t (.base b)).map id=_ at h;simpa [DescriptorTupleLoad.cfg,owners] using h
    | pchild b=>apply hf';intro q;change Bank.pchild b≠Bank.base q;simp
    | pwork=>apply hf';intro q;change Bank.pwork≠Bank.base q;simp
    | mag o=>apply hf';intro q;change Bank.mag o≠Bank.base q;simp
    | wwork=>apply hf';intro q;change Bank.wwork≠Bank.base q;simp
  rw [E] at ht
  exact ⟨n+1,by omega,ht⟩

theorem weight_run (nz jp jnz:Bool) (s:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool) (weights:DescriptorWeight.Owner→List Bool)
    (m:List Bool) (sgn:Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorDynamicWeight.machine nz jp jnz)) n
      (DescriptorDynamicWeight.cfg (.penalty DescriptorDynamicWeight.pstart) none (fun i=>s (.source i)) data weights)
      (DescriptorDynamicWeight.cfg (.done sgn) none (Function.update (fun i=>s (.source i)) 18 m) data weights)):
    Ticks (TM2.step (machine nz jp jnz)) (n+1)
      (cfg (some weightStart) none (DescriptorTupleLoad.owners s tail) data weights)
      (cfg (some (.job sgn (.emit DescriptorTupleEmit.emitStart))) none
        (DescriptorTupleLoad.owners (Function.update s (.source 18) m) tail) data weights):=by
  have hr:Related dlayout Phase.weight (fun _=>.done)
      (DescriptorDynamicWeight.cfg (.penalty DescriptorDynamicWeight.pstart) none (fun i=>s (.source i)) data weights)
      (cfg (some weightStart) none (DescriptorTupleLoad.owners s tail) data weights):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;cases q <;> simp [project,dlayout,dslot,cfg,owners,DescriptorTupleLoad.owners,DescriptorDynamicWeight.cfg,DescriptorDynamicWeight.owners]
  obtain ⟨z,hz,hp,hf⟩:=relocate_active_prefix dlayout Phase.weight (fun _=>.done)
    (DescriptorDynamicWeight.machine nz jp jnz) (machine nz jp jnz) terminal
    (by intro q h;cases q <;> simp_all [terminal,DescriptorDynamicWeight.machine])
    (by intro q h;cases q <;> first | rfl | exact False.elim (h trivial)) h rfl hr
  have he:z=cfg (some (.weight (.done sgn))) none (DescriptorTupleLoad.owners (Function.update s (.source 18) m) tail) data weights:=by
    obtain ⟨hl,hv,hp⟩:=hp
    cases z with
    | mk l v stk=>
      change l=some (.weight (.done sgn)) at hl;change v=none at hv
      subst l;subst v
      have E:stk=owners (DescriptorTupleLoad.owners (Function.update s (.source 18) m) tail) data weights:=by
        funext b
        have get (q:DescriptorDynamicWeight.Bank):stk (dslot q)=DescriptorDynamicWeight.owners (Function.update (fun i=>s (.source i)) 18 m) data weights q:=by
          have H:=congrFun hp q;change (stk (dslot q)).map id=_ at H;simpa [DescriptorDynamicWeight.cfg] using H
        cases b with
        | pchild b=>exact get (.pchild b)
        | pwork=>exact get .pwork
        | mag o=>exact get (.mag o)
        | wwork=>exact get .wwork
        | base b=>cases b with
          | none=>apply hf;intro q;cases q <;> simp [dlayout,dslot]
          | some b=>cases b with
            | child b=>apply hf;intro q;cases q <;> simp [dlayout,dslot]
            | work=>apply hf;intro q;cases q <;> simp [dlayout,dslot]
            | source i=>
              have H:=get (.context i)
              by_cases hi:i=18 <;> simpa [dslot,DescriptorDynamicWeight.owners,owners,DescriptorTupleLoad.owners,Function.update,hi] using H
      rw [E];rfl
  rw [he] at hz
  have hnext:TM2.step (machine nz jp jnz) (cfg (some (.weight (.done sgn))) none (DescriptorTupleLoad.owners (Function.update s (.source 18) m) tail) data weights)=
    some (cfg (some (.job sgn (.emit DescriptorTupleEmit.emitStart))) none (DescriptorTupleLoad.owners (Function.update s (.source 18) m) tail) data weights):=rfl
  exact ticks_join hz (ticks_one hnext)

theorem job_run (nz jp jnz sgn:Bool) (s z:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool)
    (weights:DescriptorWeight.Owner→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorTupleEmit.machine penaltyMap penalty_inj .pair sgn)) n
      (DescriptorTupleEmit.cfg (some (.emit DescriptorTupleEmit.emitStart)) s tail)
      (DescriptorTupleEmit.cfg none z tail)):
    Ticks (TM2.step (machine nz jp jnz)) n
      (cfg (some (.job sgn (.emit DescriptorTupleEmit.emitStart))) none (DescriptorTupleLoad.owners s tail) data weights)
      (cfg (some .clearNum) none (DescriptorTupleLoad.owners z tail) data weights):=by
  have hr:Related baseLayout (.job sgn) (fun _=>.clearNum)
      (DescriptorTupleEmit.cfg (some (.emit DescriptorTupleEmit.emitStart)) s tail)
      (cfg (some (.job sgn (.emit DescriptorTupleEmit.emitStart))) none (DescriptorTupleLoad.owners s tail) data weights):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (DescriptorTupleLoad.owners s tail q).map id=_;simp [DescriptorTupleEmit.cfg]
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next baseLayout (.job sgn) (fun _=>.clearNum)
    (DescriptorTupleEmit.machine penaltyMap penalty_inj .pair sgn) (machine nz jp jnz) (fun _=>rfl) h hr
  have e:t=owners (DescriptorTupleLoad.owners z tail) data weights:=by
    funext q
    cases q with
    | base b=>have h:=congrFun hp b;change (t (.base b)).map id=_ at h;simpa [DescriptorTupleEmit.cfg,owners] using h
    | pchild b=>apply hf;intro q;change Bank.pchild b≠Bank.base q;simp
    | pwork=>apply hf;intro q;change Bank.pwork≠Bank.base q;simp
    | mag o=>apply hf;intro q;change Bank.mag o≠Bank.base q;simp
    | wwork=>apply hf;intro q;change Bank.wwork≠Bank.base q;simp
  rw [e] at ht
  exact ht

theorem clear_word (nz jp jnz:Bool) (s:DescriptorEmitJob.Bank→List Bool) (tail data:List Bool)
    (weights:DescriptorWeight.Owner→List Bool) (word:List Bool) (v:Register)
    (hw:s (.source 18)=word):
    Ticks (TM2.step (machine nz jp jnz)) (word.length+2)
      (cfg (some .clearNum) v (DescriptorTupleLoad.owners s tail) data weights)
      (cfg none none (DescriptorTupleLoad.owners (Function.update s (.source 18) []) tail) data weights):=by
  induction word generalizing s v with
  | nil=>
    have h:TM2.step (machine nz jp jnz) (cfg (some .clearNum) v (DescriptorTupleLoad.owners s tail) data weights)=
        some (cfg (some .done) none (DescriptorTupleLoad.owners (Function.update s (.source 18) []) tail) data weights):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,numBank,DescriptorTupleLoad.owners,hw]
      funext q;cases q with
      | base b=>cases b with
        | none=>rfl
        | some b=>by_cases hb:b=.source 18 <;> simp [Function.update,hb,DescriptorTupleLoad.owners,owners]
      | _=>rfl
    have hhalt:TM2.step (machine nz jp jnz) (cfg (some .done) none (DescriptorTupleLoad.owners (Function.update s (.source 18) []) tail) data weights)=
      some (cfg none none (DescriptorTupleLoad.owners (Function.update s (.source 18) []) tail) data weights):=rfl
    simpa using ticks_join (ticks_one h) (ticks_one hhalt)
  | cons a as ih=>
    let s':=Function.update s (.source 18) as
    have h:TM2.step (machine nz jp jnz) (cfg (some .clearNum) v (DescriptorTupleLoad.owners s tail) data weights)=
        some (cfg (some .clearNum) (some a) (DescriptorTupleLoad.owners s' tail) data weights):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,numBank,DescriptorTupleLoad.owners,hw,s']
      funext q;cases q with
      | base b=>cases b with
        | none=>rfl
        | some b=>by_cases hb:b=.source 18 <;> simp [Function.update,hb,DescriptorTupleLoad.owners,owners]
      | _=>rfl
    have H:=ih s' (some a) (by simp [s'])
    have he:Function.update s' (.source 18) []=Function.update s (.source 18) []:=by simp [s']
    rw [he] at H
    simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ticks_join (ticks_one h) H
end SharpSparseBases.Algorithm.Binary.PenaltyTupleCore
