module
public import SharpSparseBases.AlgorithmMachinePenaltyContext
import Mathlib.Tactic

/-! Actual source penalty evaluation from retained unary context and
one physical y-major table. Paid setup, both actual mark-row reads,
finite flag storage, and actual scratch retirement. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyEval
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev K:=PenaltyContext.K
abbrev Bank:=FiniteFanout.Bank CellMarkPenalty.Bank 8
abbrev Alphabet:=FiniteFanout.Alphabet (B:=CellMarkPenalty.Bank) (S:=8)
abbrev Register:=Option Bool
inductive Phase | setup (p:FiniteFanout.Phase K) | child (p:CellMarkPenalty.Phase)
  | classify | clear (flag:Bool) (p:FiniteDrain.Phase K) | done (flag:Bool) deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def sameLayout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def childLayout:Layout CellMarkPenalty.Alphabet Alphabet:=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def clearSlots:Fin K→Bank:=fun q=>.child (PenaltyContext.slots q)
theorem clearSlot_inj:Function.Injective clearSlots:=by
  intro a b h
  exact (FiniteDrain.scratchSlots_inj PenaltyContext.keep) (FiniteFanout.Bank.child.inj h)
noncomputable def machine:Phase→Stmt
  | .setup p=>relocate sameLayout Phase.setup (fun _=>.child (.read false (.copy .take))) (PenaltyContext.machine p)
  | .child p=>relocate childLayout Phase.child (fun _=>.classify) (CellMarkPenalty.machine p)
  | .classify=>.goto fun r=>.clear (r.getD false) (FiniteDrain.start K)
  | .clear f p=>relocate sameLayout (.clear f) (fun _=>.done f) (FiniteDrain.machine clearSlots p)
  | .done _=>.halt
def cfg (p:Phase) (r:Register) (child:CellMarkPenalty.Bank→List Bool) (src:Fin 8→List Bool):Cfg:=
  ⟨some p,r,FiniteFanout.owners child src⟩
theorem calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | setup p=>rw [machine,relocate_calls];exact (FiniteFanout.calls PenaltyContext.slots (FiniteDrain.scratchSlots_inj PenaltyContext.keep) PenaltyContext.routes p).trans (by decide)
  | child p=>rw [machine,relocate_calls];exact CellMarkPenalty.calls p
  | clear f p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls clearSlots p).trans (by decide)
  | _=>simp [machine,stackCalls]

theorem setup_run (x N a C d i j:ℕ) (data:List Bool):
    let src:=PenaltyContext.src x N a C d i j
    let child:=PenaltyContext.persistent data
    let out:=(CellMarkPenalty.input x N a d C i j data).stk
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ src+1)
      (cfg (.setup (.run (LocalRouteCopy.firstPhase K))) none child src)
      (cfg (.child (.read false (.copy .take))) none out src):=by
  intro src child out
  obtain ⟨z,h,hl,hv,hchild,hsrc,hwork⟩:=PenaltyContext.encoded_setup x N a C d i j data
  have hz:z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hhalt:TM2.step PenaltyContext.machine z=some ⟨none,none,z.stk⟩:=by rw [hz];rfl
  have hr:Related sameLayout Phase.setup (fun _=>.child (.read false (.copy .take)))
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none child src)
      (cfg (.setup (.run (LocalRouteCopy.firstPhase K))) none child src):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (FiniteFanout.owners child src q).map id=_;simp [FiniteFanout.cfg]
  obtain ⟨s,hs,hp,_⟩:=halt_to_next sameLayout Phase.setup (fun _=>.child (.read false (.copy .take)))
    PenaltyContext.machine machine (fun _=>rfl) (ticks_join h (ticks_one hhalt)) hr
  have e:s=FiniteFanout.owners out src:=by
    funext q
    have hq:=congrFun hp q
    change (s q).map id=z.stk q at hq
    rw [List.map_id] at hq
    rw [hq]
    cases q with
    | child b=>exact hchild b
    | source r=>exact hsrc r
    | work=>exact hwork
  rw [e] at hs
  exact hs

theorem child_run (x N a C d i j:ℕ) (data:List Bool) (src:Fin 8→List Bool)
    (flag:Bool) (n:ℕ) (h:Ticks (TM2.step CellMarkPenalty.machine) n (CellMarkPenalty.input x N a d C i j data) (CellMarkPenalty.output x N a d C data flag)):
    Ticks (TM2.step machine) n
      (cfg (.child (.read false (.copy .take))) none (CellMarkPenalty.input x N a d C i j data).stk src)
      (cfg .classify (some flag) (CellMarkPenalty.output x N a d C data flag).stk src):=by
  have hr:Related childLayout Phase.child (fun _=>.classify)
      (CellMarkPenalty.input x N a d C i j data)
      (cfg (.child (.read false (.copy .take))) none (CellMarkPenalty.input x N a d C i j data).stk src):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (((CellMarkPenalty.input x N a d C i j data).stk q).map id)=_;simp
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next childLayout Phase.child (fun _=>.classify)
    CellMarkPenalty.machine machine (fun _=>rfl) h hr
  have e:s=FiniteFanout.owners (CellMarkPenalty.output x N a d C data flag).stk src:=by
    funext q
    cases q with
    | child b=>
      have h:=congrFun hp b
      change (s (.child b)).map id=(CellMarkPenalty.output x N a d C data flag).stk b at h
      rw [List.map_id] at h
      exact h
    | source r=>apply hf;intro b;change FiniteFanout.Bank.source r≠FiniteFanout.Bank.child b;simp
    | work=>apply hf;intro b;change FiniteFanout.Bank.work≠FiniteFanout.Bank.child b;simp
  rw [e] at hs
  exact hs

theorem clear_run (x N a C d:ℕ) (data:List Bool) (src:Fin 8→List Bool) (flag:Bool) (U:ℕ)
    (hU:∀ b,(FiniteFanout.owners (CellMarkPenalty.output x N a d C data flag).stk src b).length≤U):
    ∃ n≤K*(U+1)+2,Ticks (TM2.step machine) n
      (cfg .classify (some flag) (CellMarkPenalty.output x N a d C data flag).stk src)
      (cfg (.done flag) none (PenaltyContext.persistent data) src):=by
  let s:=FiniteFanout.owners (CellMarkPenalty.output x N a d C data flag).stk src
  have hstart:TM2.step machine (cfg .classify (some flag) (CellMarkPenalty.output x N a d C data flag).stk src)=
      some ⟨some (.clear flag (FiniteDrain.start K)),some flag,s⟩:=rfl
  obtain ⟨n,hn,h⟩:=FiniteDrain.encoded clearSlots clearSlot_inj s (some flag) U hU
  have hr:Related sameLayout (Phase.clear flag) (fun _=>Phase.done flag)
      (FiniteDrain.cfg (some (FiniteDrain.start K)) (some flag) s)
      ⟨some (.clear flag (FiniteDrain.start K)),some flag,s⟩:=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (s q).map id=s q;simp
  obtain ⟨t,ht,hp,_⟩:=halt_to_next sameLayout (Phase.clear flag) (fun _=>Phase.done flag)
    (FiniteDrain.machine clearSlots) machine (fun _=>rfl) h hr
  have e:t=FiniteFanout.owners (PenaltyContext.persistent data) src:=by
    funext q
    have hq:=congrFun hp q
    change (t q).map id=FiniteDrain.clearedFrom clearSlots 0 s q at hq
    rw [List.map_id] at hq
    rw [hq]
    cases q with
    | source q=>simp [FiniteDrain.clearedFrom,clearSlots,s,FiniteFanout.owners]
    | work=>simp [FiniteDrain.clearedFrom,clearSlots,s,FiniteFanout.owners]
    | child b=>
      by_cases hb:b=PenaltyContext.tableBank
      · subst b
        have hno:¬∃ q:Fin K, (FiniteFanout.Bank.child PenaltyContext.tableBank:Bank)=clearSlots q:=by
          rintro ⟨q,e⟩
          have e':PenaltyContext.tableBank=PenaltyContext.slots q:=FiniteFanout.Bank.child.inj e
          have h':PenaltyContext.keep PenaltyContext.tableBank=false:=(FiniteDrain.scratchSlots_exact PenaltyContext.keep _).mp ⟨q,e'⟩
          simp [PenaltyContext.keep] at h'
        have hno':¬∃ q:Fin K,0≤q.val ∧ (FiniteFanout.Bank.child PenaltyContext.tableBank:Bank)=clearSlots q:=by
          rintro ⟨q,_,e⟩;exact hno ⟨q,e⟩
        rw [FiniteDrain.clearedFrom,ite_eq_right hno']
        rfl
      · have hk:PenaltyContext.keep b=false:=by simp [PenaltyContext.keep,hb]
        obtain ⟨q,e⟩:=(FiniteDrain.scratchSlots_exact PenaltyContext.keep b).mpr hk
        have hy:∃ q:Fin K,0≤q.val ∧ (FiniteFanout.Bank.child b:Bank)=clearSlots q:=⟨q,by omega,congrArg FiniteFanout.Bank.child e⟩
        rw [FiniteDrain.clearedFrom,ite_eq_left hy]
        simp [FiniteFanout.owners,PenaltyContext.persistent,hb]
  rw [e] at ht
  exact ⟨n+1,by omega,by simpa [Nat.add_comm,cfg] using ticks_join (ticks_one hstart) ht⟩

theorem encoded_source {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)) (x:Fin R) (a d:Fin N) (i j U:ℕ)
    (hU:∀ b,(FiniteFanout.owners (CellMarkPenalty.output x.val N a.val d.val C (CellMarkPenalty.table marks)
      (decide (i<j ∧ ¬Disjoint (marks x a) (marks x d)))).stk
      (PenaltyContext.src x.val N a.val C d.val i j) b).length≤U):
    let src:=PenaltyContext.src x.val N a.val C d.val i j
    let data:=CellMarkPenalty.table marks
    let flag:=decide (i<j ∧ ¬Disjoint (marks x a) (marks x d))
    let price:=LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ src+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i+j+2*C+6+K*(U+1)+3
    ∃ n≤price,Ticks (TM2.step machine) n (cfg (.setup (.run (LocalRouteCopy.firstPhase K))) none (PenaltyContext.persistent data) src)
      (cfg (.done flag) none (PenaltyContext.persistent data) src):=by
  intro src data flag price
  have hsetup:=setup_run x.val N a.val C d.val i j data
  obtain ⟨n,hn,h⟩:=CellMarkPenalty.encoded_source marks x a d i j
  have hchild:=child_run x.val N a.val C d.val i j data src flag n h
  obtain ⟨t,ht,hclear⟩:=clear_run x.val N a.val C d.val data src flag U hU
  refine ⟨LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ src+1+n+t,?_,ticks_join (ticks_join hsetup hchild) hclear⟩
  unfold price;omega
end SharpSparseBases.Algorithm.Binary.PenaltyEval
