module
public import SharpSparseBases.AlgorithmMachineTwoDirectRankTape
public import SharpSparseBases.AlgorithmMachineTwoFixedRowHost

/-! Actual dense sample branch and fixed-row finish/singleton branch
share the physically recovered rank table and unary N template.
The source is compact dense I/M and unary x, not trial boxes or a
supplied rank table. Preserve original sampled queue and fixed output. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectSampleFixed
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev A:=TwoDirectRankFront.Bank
abbrev B:=TwoFixedRowHost.Bank
abbrev Bank:=A⊕B
local instance aEq:DecidableEq A:=TwoDirectRankFront.bEq
local instance bEq:DecidableEq B:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | sample (p:TwoDirectRankFront.Phase) | fixed (p:TwoFixedRowHost.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def lib (j:TwoFrameLibrary.Base):A:=.inr (.inl (TwoDirectRankFront.libBank j))
def tableOwner:A:=lib .table
def zeroOwner:A:=lib .zeroN
def sampleOwner:A:=lib .tail
def rowOwner:B:=.inr (.single (.emit .row))
def finishOwner:B:=.inr (.finish (.set .mask))
def singletonOwner:B:=.inr (.single (.emit .out))
def route:B→Option A
  | .inl (.read (.packet .source))=>some tableOwner
  | .inr (.single .zero)=>some zeroOwner
  | _=>none
theorem route_cases {j:B} {k:A} (h:route j=some k):
    (j=.inl TwoFixedRow.tableOwner ∧ k=tableOwner) ∨ (j=.inr (.single .zero) ∧ k=zeroOwner):=by
  cases j with
  | inl j=>cases j with
    | read j=>cases j with
      | packet j=>
        cases j <;> simp [route,TwoFixedRow.tableOwner] at h ⊢
        exact h.symm
      | index=>simp [route] at h
    | _=>simp [route] at h
  | inr j=>cases j with
    | single j=>
      cases j <;> simp [route] at h ⊢
      exact h.symm
    | _=>simp [route] at h
theorem table_ne_zero:tableOwner≠zeroOwner:=by intro h;cases h
theorem route_inj {i j:B} {k:A} (hi:route i=some k) (hj:route j=some k):i=j:=by
  rcases route_cases hi with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;> rcases route_cases hj with ⟨rfl,hb⟩|⟨rfl,hb⟩
  all_goals first | rfl | exact (table_ne_zero (ha.symm.trans hb)).elim | exact (table_ne_zero (hb.symm.trans ha)).elim
def sampleLayout:Layout TwoDirectRankFront.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def fixedSlot (j:B):Bank:=match route j with | none=>.inr j | some k=>.inl k
def fixedLayout:Layout TwoFixedRowHost.Alphabet Alphabet:=
  ⟨⟨fixedSlot,by
    intro i j h
    cases hi:route i <;> cases hj:route j <;> simp [fixedSlot,hi,hj] at h
    · exact h
    · subst_vars;exact route_inj hi hj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .sample p=>relocate sampleLayout Phase.sample (fun _=>.fixed (.row (.copy 0 .take))) (TwoDirectRankFront.machine p)
  | .fixed p=>relocate fixedLayout Phase.fixed (fun _=>.done) (TwoFixedRowHost.machine p)
  | .done=>.halt
def owners (a:A→List Bool) (b:B→List Bool):Bank→List Bool
  | .inl j=>a j
  | .inr j=>if (route j).isSome then [] else b j
def cfg (q:Option Phase) (r:Register) (a:A→List Bool) (b:B→List Bool):Cfg:=⟨q,r,owners a b⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | sample p=>rw [machine,relocate_calls];exact TwoDirectRankFront.calls p
  | fixed p=>rw [machine,relocate_calls];exact (TwoFixedRowHost.calls p).trans (by decide)
  | _=>decide
variable {N r:ℕ}
def sampleOutput (T:TwoTable N r N):A→List Bool:=
  (TwoDirectRankFront.cfg none (TwoDenseRankPreserve.finalWords T)
    (TwoAllDirectSource.cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] [])
      (TwoAllTrials.output T).stk).stk).stk
def input (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg (some (.sample (.copy .take))) none (TwoDirectRankFront.initial T).stk (TwoFixedRowHost.input T x).stk
def middle (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg (some (.fixed (.row (.copy 0 .take)))) none (sampleOutput T) (TwoFixedRowHost.input T x).stk
def output (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg none (some false) (sampleOutput T) (TwoFixedRowHost.output T x).stk
theorem table_exact (T:TwoTable N r N):sampleOutput T tableOwner=TwoFixedRow.table T:=by rfl
theorem zero_exact (T:TwoTable N r N):sampleOutput T zeroOwner=List.replicate N false:=by rfl
theorem sample_exact (T:TwoTable N r N):sampleOutput T sampleOwner=TrialList.queueWire ((directSampleTrials T).map TwoAllTrials.payload):=by rfl
theorem fixed_projection (T:TwoTable N r N) (x:Fin N) (after:Bool):
    let f:=if after then (TwoFixedRowHost.output T x).stk else (TwoFixedRowHost.input T x).stk
    project fixedLayout (owners (sampleOutput T) f)=f:=by
  intro f
  funext j
  change (owners _ _ (fixedSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [fixedSlot,h,owners]
  | some k=>
    rcases route_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show fixedSlot (.inl TwoFixedRow.tableOwner)=.inl tableOwner from rfl]
      change sampleOutput T tableOwner=_
      rw [table_exact]
      cases after <;> rfl
    · rw [show fixedSlot (.inr (.single .zero))=.inl zeroOwner from rfl]
      change sampleOutput T zeroOwner=_
      rw [zero_exact]
      cases after <;> rfl
theorem sample_stage (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:0<N) (hr:0<r) (hNX:N≤X) (hrX:r≤X):
    ∃ n≤TwoDirectRankFront.clock X N N r,Ticks (TM2.step machine) n (input T x) (middle T x):=by
  obtain ⟨n,hn,h⟩:=TwoDirectRankFront.actual X T hN hr hN hNX hNX hrX
  have hr:Related sampleLayout Phase.sample (fun _=>.fixed (.row (.copy 0 .take))) (TwoDirectRankFront.initial T) (input T x):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((TwoDirectRankFront.initial T).stk j).map id=_
    rw [List.map_id]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next sampleLayout Phase.sample (fun _=>.fixed (.row (.copy 0 .take)))
    TwoDirectRankFront.machine machine (fun _=>rfl) h hr
  have e:u=(middle T x).stk:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j
             change (u (.inl j)).map id=(middle T x).stk (.inl j) at h
             simpa using h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u
  exact ⟨n,hn,hu⟩
theorem actual (X:ℕ) (T:TwoTable N r N) (x:Fin N) (hN:0<N) (hr:0<r) (hNX:N≤X) (hrX:r≤X):
    ∃ n≤TwoDirectRankFront.clock X N N r+TwoFixedRow.price N (TwoFixedRow.table T).length+
      TwoFixedRowTrials.price N N r (TwoFixedRow.ranks T x).length+1+1,
      Ticks (TM2.step machine) n (input T x) (output T x):=by
  obtain ⟨n,hn,h1⟩:=sample_stage X T x hN hr hNX hrX
  obtain ⟨v,hv,h2⟩:=TwoFixedRowHost.actual T x
  have hr:Related fixedLayout Phase.fixed (fun _=>.done) (TwoFixedRowHost.input T x) (middle T x):=
    ⟨rfl,rfl,fixed_projection T x false⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next fixedLayout Phase.fixed (fun _=>.done) TwoFixedRowHost.machine machine (fun _=>rfl) h2 hr
  have e:u=(output T x).stk:=by
    funext j
    by_cases hj:∃ k,j=fixedSlot k
    · obtain ⟨k,rfl⟩:=hj
      have h:=congrFun hp k
      have h2:=congrFun (fixed_projection T x true) k
      change (u (fixedSlot k)).map id= _ at h
      change ((output T x).stk (fixedSlot k)).map id= _ at h2
      simp only [List.map_id] at h h2
      exact h.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>rfl
      | inr j=>
        cases h:route j with
        | none=>exact (hj ⟨j,by simp [fixedSlot,h]⟩).elim
        | some k=>simp [output,middle,cfg,owners,h]
  subst u
  have h3:Ticks (TM2.step machine) 1 ⟨some .done,(some false),(output T x).stk⟩ (output T x):=ticks_one rfl
  exact ⟨n+v+1,by omega,ticks_join (ticks_join h1 hu) h3⟩
end SharpSparseBases.Algorithm.Binary.TwoDirectSampleFixed
