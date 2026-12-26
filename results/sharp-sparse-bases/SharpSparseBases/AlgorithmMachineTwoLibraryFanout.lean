module
public import SharpSparseBases.AlgorithmMachineTwoLibrarySource
public import SharpSparseBases.AlgorithmMachineTwoFrameFanout

/-! Alias the deduplicated physically computed library directly into
the true sample-trial frame. Each source word exists once in the
library; every required copy is made by charged finite fanout. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoFrameLibrary TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
abbrev Child:=TwoSampleTrialMachine.Bank
abbrev S:=Fintype.card Base
abbrev D:=TwoFrameFanout.D
noncomputable def equiv:Base≃Fin S:=Fintype.equivFin Base
noncomputable def routeIndex (j:Fin D):Fin S :=
  equiv (route (TwoFramePlanTrial.plan (TwoFrameFanout.slots j)))
abbrev Bank:=TwoLibraryOps.Bank⊕(Child⊕Unit)
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | prep (p:TwoLibraryProgram.Phase 32) | fan (p:FiniteFanout.Phase D)
  | trial (p:TwoSampleTrialMachine.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def prepLayout:Layout TwoLibraryOps.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def fanSlot:FiniteFanout.Bank Child S→Bank
  | .child j=>.inr (.inl j)
  | .source i=>.inl (TwoLibraryOps.base (equiv.symm i))
  | .work=>.inr (.inr ())
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
noncomputable def fanLayout:Layout (FiniteFanout.Alphabet (B:=Child) (S:=S)) Alphabet:=
  ⟨⟨fanSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl) | (rename_i a b;apply congrArg FiniteFanout.Bank.source;apply equiv.symm.injective;exact Sum.inl.inj (TwoLibraryOps.Bank.data.inj (Sum.inl.inj h))) | (exact congrArg FiniteFanout.Bank.child (Sum.inl.inj (Sum.inr.inj h)))⟩,
   fun _=>Equiv.refl Bool⟩
def trialLayout:Layout TwoSampleTrialMachine.Alphabet Alphabet:=
  ⟨⟨fun j=>.inr (.inl j),fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)⟩,fun _=>Equiv.refl Bool⟩
noncomputable def fanMachine:=FiniteFanout.machine TwoFrameFanout.slots TwoFrameFanout.slot_injective routeIndex
noncomputable def machine:Phase→Stmt
  | .prep p=>relocate prepLayout Phase.prep (fun _=>.fan (.run (LocalRouteCopy.firstPhase D))) (TwoLibraryProgram.machine TwoLibrarySource.ops p)
  | .fan p=>relocate fanLayout Phase.fan (fun _=>.trial (.sample (.initial (.generate (.generate true TwoTableLoop.start))))) (fanMachine p)
  | .trial p=>relocate trialLayout Phase.trial (fun _=>.done) (TwoSampleTrialMachine.machine p)
  | .done=>.halt

def owners (lib:TwoLibraryOps.Bank→List Bool) (child:Child→List Bool):Bank→List Bool
  | .inl j=>lib j | .inr (.inl j)=>child j | _=>[]
def cfg (q:Option Phase) (lib:TwoLibraryOps.Bank→List Bool) (child:Child→List Bool):Cfg:=⟨q,none,owners lib child⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | prep p=>rw [machine,relocate_calls];exact (TwoLibraryProgram.calls _ p).trans (by decide)
  | fan p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | trial p=>rw [machine,relocate_calls];exact TwoSampleTrialMachine.stack_calls p
  | done=>decide
noncomputable def sourceWords (lib:TwoLibraryOps.Bank→List Bool):Fin S→List Bool:=fun i=>lib (TwoLibraryOps.base (equiv.symm i))
noncomputable def price (lib:TwoLibraryOps.Bank→List Bool):ℕ:=LocalRouteCopy.priceFrom routeIndex ⟨0,TwoFrameFanout.pos⟩ (sourceWords lib)
theorem prep_stage (s u:TwoLibraryOps.Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (TwoLibraryProgram.machine TwoLibrarySource.ops)) n
      (TwoLibraryProgram.cfg (some (TwoLibraryProgram.entry TwoLibrarySource.ops 0)) s) (TwoLibraryProgram.cfg none u)):
    Ticks (TM2.step machine) n (cfg (some (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0))) s (fun _=>[]))
      (cfg (some (.fan (.run (LocalRouteCopy.firstPhase D)))) u (fun _=>[])):=by
  have hr:Related prepLayout Phase.prep (fun _=>.fan (.run (LocalRouteCopy.firstPhase D)))
      (TwoLibraryProgram.cfg (some (TwoLibraryProgram.entry TwoLibrarySource.ops 0)) s)
      (cfg (some (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0))) s (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (s j).map id=s j;simp
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next prepLayout Phase.prep (fun _=>.fan (.run (LocalRouteCopy.firstPhase D)))
      (TwoLibraryProgram.machine TwoLibrarySource.ops) machine (fun _=>rfl) h hr
  have he:z=owners u (fun _=>[]):=by
    funext j;cases j with
    | inl j=>have hh:=congrFun hp j;change (z (.inl j)).map id=_ at hh;change z (.inl j)=u j;simpa using hh
    | inr j=>rw [hf (.inr j) (by intro k e;cases e)];cases j <;> rfl
  subst z;exact hz

theorem fan_stage (lib:TwoLibraryOps.Bank→List Bool):
    Ticks (TM2.step machine) (price lib+1)
      (cfg (some (.fan (.run (LocalRouteCopy.firstPhase D)))) lib (fun _=>[]))
      (cfg (some (.trial (.sample (.initial (.generate (.generate true TwoTableLoop.start)))))) lib
        (fun j=>lib (TwoLibraryOps.base (route (TwoFramePlanTrial.plan j))))):=by
  let words:=sourceWords lib
  let child:=fun j:Child=>lib (TwoLibraryOps.base (route (TwoFramePlanTrial.plan j)))
  let start:=Phase.trial (.sample (.initial (.generate (.generate true TwoTableLoop.start))))
  obtain ⟨v,h,hz,hv,hchild,_,hsrc,hw⟩:=FiniteFanout.encoded_active TwoFrameFanout.slots TwoFrameFanout.slot_injective routeIndex
    (fun _=>[]) words TwoFrameFanout.pos (fun _=>rfl)
  have hchild' (j:Child):v.stk (.child j)=child j:=by
    have hh:=hchild (TwoFrameFanout.bankEquiv j)
    change (v.stk (.child (TwoFrameFanout.bankEquiv.symm (TwoFrameFanout.bankEquiv j))))=
      words (equiv (route (TwoFramePlanTrial.plan (TwoFrameFanout.bankEquiv.symm (TwoFrameFanout.bankEquiv j))))) at hh
    rw [TwoFrameFanout.bankEquiv.symm_apply_apply] at hh
    simpa [words,sourceWords,child] using hh
  have hfinal:v=⟨some .done,none,FiniteFanout.owners child words⟩:=by
    cases v;congr
    funext j;cases j <;> first | exact hchild' _ | exact hsrc _ | exact hw
  rw [hfinal] at h
  have hhalt:Ticks (TM2.step fanMachine) 1 ⟨some .done,none,FiniteFanout.owners child words⟩
      ⟨none,none,FiniteFanout.owners child words⟩:=ticks_one rfl
  have h:=ticks_join h hhalt
  have hr:Related fanLayout Phase.fan (fun _=>start)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase D))) none (fun _=>[]) words)
      (cfg (some (.fan (.run (LocalRouteCopy.firstPhase D)))) lib (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,fanLayout,fanSlot,cfg,owners,FiniteFanout.cfg,FiniteFanout.owners,words,sourceWords]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next fanLayout Phase.fan (fun _=>start) fanMachine machine (fun _=>rfl) h hr
  have he:z=owners lib child:=by
    funext j;cases j with
    | inr j=>cases j with
      | inl j=>have h:=congrFun hp (.child j);change (z (.inr (.inl j))).map id=child j at h;change z (.inr (.inl j))=child j;simpa using h
      | inr j=>cases j;have h:=congrFun hp FiniteFanout.Bank.work;change (z (.inr (.inr ()))).map id=[] at h;change z (.inr (.inr ()))=[];simpa using h
    | inl j=>cases j with
      | data j=>cases j with
        | inl j=>
          have h:=congrFun hp (.source (equiv j))
          change (z (.inl (TwoLibraryOps.base (equiv.symm (equiv j))))).map id=words (equiv j) at h
          rw [equiv.symm_apply_apply,List.map_id] at h
          simpa [words,sourceWords,owners,TwoLibraryOps.base] using h
        | inr q=>exact hf _ (by intro k;cases k <;> simp [fanLayout,fanSlot,TwoLibraryOps.base])
      | work j=>exact hf _ (by intro k;cases k <;> simp [fanLayout,fanSlot,TwoLibraryOps.base])
  subst z;exact hz
end SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
