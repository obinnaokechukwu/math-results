module
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptRoute
public import SharpSparseBases.AlgorithmMachinePivotAllFanout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawAttemptMachine
open Turing StackLinker CountedStackCompiler ConditionalTM2
open PivotRawAttemptRoute
abbrev RawBank (d:ℕ):=Raw (d+2)
abbrev AtomBank (d:ℕ):=PivotAtomicCore.Bank d
abbrev SrcBank (d:ℕ):=PivotDenseFrame.Source (d+2)
inductive Bank (d:ℕ) | raw (b:RawBank d) | atom (b:AtomBank d) | prep (b:PivotDensePrepared.Bank (d+2)) | work (collect:Bool)
deriving DecidableEq,Repr,Fintype
instance (d:ℕ):Nonempty (AtomBank d):=⟨.eligible .out⟩
instance (d:ℕ):Nonempty (SrcBank d):=⟨.empty⟩
inductive Phase (d A S:ℕ)
 | prefill (p:FiniteFanout.Phase A) | compute (p:PivotAtomicCore.Phase d)
 | collect (p:FiniteFanout.Phase S) | candidate (p:PivotDensePrepared.Phase (d+2) (PivotDenseFrame.destCount (d+2))) | done
abbrev Control (d:ℕ):=Phase d (Fintype.card (AtomBank d)) (Fintype.card (SrcBank d))
abbrev Alphabet {d:ℕ} (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Store (d:ℕ):=Bank d→List Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (@Alphabet d) (Control d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (@Alphabet d) (Control d) Register
noncomputable def prefillSlot {d:ℕ}:FiniteFanout.Bank (AtomBank d) (Fintype.card (RawBank d))→Bank d
 | .child j=>.atom j | .source i=>.raw ((PivotAllFanout.sourceIndex (RawBank d)).symm i) | .work=>.work false
noncomputable def prefillLayout (d:ℕ):Layout (@FiniteFanout.Alphabet (AtomBank d) (Fintype.card (RawBank d))) (@Alphabet d):=
 ⟨⟨prefillSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h;rfl) | simp_all [prefillSlot]⟩,fun _=>Equiv.refl Bool⟩
def atomLayout (d:ℕ):Layout (@PivotAtomicCore.Alphabet d) (@Alphabet d):=
 ⟨⟨Bank.atom,fun _ _ h=>Bank.atom.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def collectSlot {d:ℕ}:FiniteFanout.Bank (SrcBank d) (Fintype.card (RawBank d⊕AtomBank d))→Bank d
 | .child j=>.prep (.source (PivotDenseFrame.sourceIndex (d+2) j))
 | .source i=>Sum.elim Bank.raw Bank.atom ((PivotAllFanout.sourceIndex (RawBank d⊕AtomBank d)).symm i)
 | .work=>.work true
noncomputable def collectInv {d:ℕ}:Bank d→FiniteFanout.Bank (SrcBank d) (Fintype.card (RawBank d⊕AtomBank d))
 | .raw b=>.source (PivotAllFanout.sourceIndex _ (.inl b))
 | .atom b=>.source (PivotAllFanout.sourceIndex _ (.inr b))
 | .prep (.source i)=>.child ((PivotDenseFrame.sourceIndex (d+2)).symm i)
 | _=>.work
theorem collect_inj (d:ℕ):Function.Injective (@collectSlot d):=by
 apply Function.LeftInverse.injective (g:=collectInv)
 intro j;cases j with
 | child b=>simp [collectSlot,collectInv]
 | source i=>obtain ⟨a,b⟩:=((PivotAllFanout.sourceIndex (RawBank d⊕AtomBank d))).surjective i
             subst i;cases a <;> simp [collectSlot,collectInv]
 | work=>rfl
noncomputable def collectLayout (d:ℕ):Layout (@FiniteFanout.Alphabet (SrcBank d) (Fintype.card (RawBank d⊕AtomBank d))) (@Alphabet d):=
 ⟨⟨collectSlot,collect_inj d⟩,fun _=>Equiv.refl Bool⟩
def prepLayout (d:ℕ):Layout (@PivotDensePrepared.Alphabet (d+2)) (@Alphabet d):=
 ⟨⟨Bank.prep,fun _ _ h=>Bank.prep.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {d:ℕ}:Control d→Stmt d
 | .prefill p=>relocate (prefillLayout d) Phase.prefill (fun _=>.compute (.tokens (PivotTokenFields.phaseAt (d+4) 0))) (PivotAllFanout.machine (@initRoute d) p)
 | .compute p=>relocate (atomLayout d) Phase.compute (fun _=>.collect (.run (LocalRouteCopy.firstPhase (Fintype.card (SrcBank d))))) (PivotAtomicCore.machine p)
 | .collect p=>relocate (collectLayout d) Phase.collect (fun _=>.candidate (.copy (.run (LocalRouteCopy.firstPhase (PivotDenseFrame.destCount (d+2)))))) (PivotAllFanout.machine (@finalRoute d) p)
 | .candidate p=>relocate (prepLayout d) Phase.candidate (fun _=>.done) (PivotDensePrepared.machine 0 (lastAxis d) p)
 | .done=>.load (fun _=>none) .halt
def cfg {d:ℕ} (q:Option (Control d)) (v:Register) (s:Store d):Cfg d:=⟨q,v,s⟩
def init {d:ℕ} (raw:RawBank d→List Bool):Store d
 | .raw j=>raw j | _=>[]
noncomputable def start {d:ℕ} (raw:RawBank d→List Bool):Cfg d:=
 cfg (some (.prefill (.run (LocalRouteCopy.firstPhase (Fintype.card (AtomBank d)))))) none (init raw)
def outKey (d:ℕ):Bank d:=.prep (PivotDensePrepared.queueKey (d+2))
theorem stack_calls {d:ℕ} (p:Control d):stackCalls (machine p)≤4:=by
 cases p with
 | prefill p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
 | compute p=>rw [machine,relocate_calls];exact PivotAtomicCore.stack_calls p
 | collect p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
 | candidate p=>rw [machine,relocate_calls];exact PivotDensePrepared.stack_calls _ _ p
 | done=>simp [machine,stackCalls]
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


theorem execute {d:ℕ} (raw:RawBank d→List Bool) (a:PivotAtomicCore.Store d)
 (n:ℕ) (h:Ticks (TM2.step (@PivotAtomicCore.machine d)) n
   (PivotAtomicCore.cfg (some (.tokens (PivotTokenFields.phaseAt (d+4) 0))) none (fun j=>raw (initRoute j)))
   (PivotAtomicCore.cfg none none a))
 (src:SrcBank d→List Bool) (hFinal:∀j,Sum.elim raw a (finalRoute j)=src j)
 (m:ℕ) (out:PivotDensePrepared.Cfg (d+2))
 (hCandidate:Ticks (TM2.step (PivotDensePrepared.machine 0 (lastAxis d))) m (PivotDensePrepared.input src) out)
 (hl:out.l=none) (hv:out.var=none):
 ∃z:Cfg d,Ticks (TM2.step machine)
    (PivotAllFanout.price (@initRoute d) raw+n+PivotAllFanout.price (@finalRoute d) (Sum.elim raw a)+m+1) (start raw) z ∧
 z.l=none ∧ z.var=none ∧ z.stk (outKey d)=out.stk (PivotDensePrepared.queueKey (d+2)) ∧
 (∀j,z.stk (.raw j)=raw j):=by
 have h1:=PivotAllFanout.encoded (@initRoute d) raw
 have hrel1:∀j,init raw ((prefillLayout d).slot j)=(FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (Fintype.card (AtomBank d))))) none (fun _=>[]) (PivotAllFanout.wordsIndex raw)).stk j:=by
   intro j;cases j <;> rfl
 obtain ⟨a1,r1,p1,f1⟩:=childRun (prefillLayout d) Phase.prefill (fun _=>.compute (.tokens (PivotTokenFields.phaseAt (d+4) 0)))
   (PivotAllFanout.machine (@initRoute d)) (fun _=>rfl) h1 (fun _=>rfl) hrel1
 have hAtom:∀j,a1 ((atomLayout d).slot j)=raw (initRoute j):=fun j=>p1 (.child j)
 have hRaw (j:RawBank d):a1 (.raw j)=raw j:=by
   have H:=p1 (.source (PivotAllFanout.sourceIndex (RawBank d) j))
   simpa [prefillLayout,prefillSlot,FiniteFanout.owners,PivotAllFanout.wordsIndex] using H
 obtain ⟨a2,r2,p2,f2⟩:=childRun (atomLayout d) Phase.compute (fun _=>.collect (.run (LocalRouteCopy.firstPhase (Fintype.card (SrcBank d)))))
   PivotAtomicCore.machine (fun _=>rfl) h (fun _=>rfl) hAtom
 have hRaw2 (j:RawBank d):a2 (.raw j)=raw j:=(f2 _ (by intro k e;cases e)).trans (hRaw j)
 have hAtom2 (j:AtomBank d):a2 (.atom j)=a j:=p2 j
 let combined:=Sum.elim raw a
 have h3:=PivotAllFanout.encoded (@finalRoute d) combined
 have hrel3:∀j,a2 ((collectLayout d).slot j)=(FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (Fintype.card (SrcBank d))))) none (fun _=>[]) (PivotAllFanout.wordsIndex combined)).stk j:=by
   intro j;cases j with
   | child j=>
     have he:a2 (.prep (.source (PivotDenseFrame.sourceIndex (d+2) j)))=[]:=
       (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
     exact he
   | source i=>
     let k:RawBank d⊕AtomBank d:=(PivotAllFanout.sourceIndex _).symm i
     change a2 (Sum.elim Bank.raw Bank.atom k)=combined k
     cases k with | inl j=>exact hRaw2 j | inr j=>exact hAtom2 j
   | work=>exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
 obtain ⟨a3,r3,p3,f3⟩:=childRun (collectLayout d) Phase.collect
   (fun _=>.candidate (.copy (.run (LocalRouteCopy.firstPhase (PivotDenseFrame.destCount (d+2))))))
   (PivotAllFanout.machine (@finalRoute d)) (fun _=>rfl) h3 (fun _=>rfl) hrel3
 have hrel4:∀j,a3 ((prepLayout d).slot j)=(PivotDensePrepared.input src).stk j:=by
   intro j;cases j with
   | source i=>
     let k:SrcBank d:=(PivotDenseFrame.sourceIndex (d+2)).symm i
     have H:=p3 (.child k)
     have he:PivotDenseFrame.sourceIndex (d+2) k=i:=by simp [k]
     change a3 (.prep (.source (PivotDenseFrame.sourceIndex (d+2) k)))=combined (finalRoute k) at H
     rw [he] at H
     exact H.trans (hFinal k)
   | child j=>
     exact (f3 _ (by intro k;cases k with
       | child k=>intro e;cases e
       | source i=>change _≠Sum.elim Bank.raw Bank.atom ((PivotAllFanout.sourceIndex _).symm i)
                   cases ((PivotAllFanout.sourceIndex (RawBank d⊕AtomBank d)).symm i) <;> intro e <;> cases e
       | work=>intro e;cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e)))
   | work=>
     exact (f3 _ (by intro k;cases k with
       | child k=>intro e;cases e
       | source i=>change _≠Sum.elim Bank.raw Bank.atom ((PivotAllFanout.sourceIndex _).symm i)
                   cases ((PivotAllFanout.sourceIndex (RawBank d⊕AtomBank d)).symm i) <;> intro e <;> cases e
       | work=>intro e;cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e)))
 rcases out with ⟨q,v,b⟩;change q=none at hl;change v=none at hv;subst q;subst v
 obtain ⟨a4,r4,p4,f4⟩:=childRun (prepLayout d) Phase.candidate (fun _=>.done)
    (PivotDensePrepared.machine 0 (lastAxis d)) (fun _=>rfl) hCandidate (fun _=>rfl) hrel4
 have h5:TM2.step machine (cfg (some .done) none a4)=some (cfg none none a4):=rfl
 refine ⟨_,ticks_join (ticks_join (ticks_join (ticks_join r1 r2) r3) r4) (ticks_one h5),rfl,rfl,?_,?_⟩
 · exact p4 _
 · intro j
   have H:=p3 (.source (PivotAllFanout.sourceIndex (RawBank d⊕AtomBank d) (.inl j)))
   have hr:a3 (.raw j)=raw j:=by simpa [collectLayout,collectSlot,FiniteFanout.owners,PivotAllFanout.wordsIndex,combined] using H
   exact (f4 _ (by intro k e;cases e)).trans hr
end SharpSparseBases.Algorithm.Binary.PivotRawAttemptMachine
