module
public import SharpSparseBases.AlgorithmMachineTwoDirectSampleFixedTape
public import SharpSparseBases.AlgorithmMachineDirectPivotHostLayout

/-! Actual shared-bank direct pivot from the sample branch's recovered
table and restored unary dimensions. The pivot child owns one width
template and all scratch, with reverse output queue. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectSamplePivot
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev A:=TwoDirectSampleFixed.Bank
abbrev B:=DirectPivotHost.Bank
abbrev Bank:=A⊕B
local instance aEq:DecidableEq A:=TwoDirectSampleFixed.bankEq2
local instance bEq:DecidableEq B:=inferInstance
local instance bankEq:DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | sample (p:TwoDirectSampleFixed.Phase) | clear | pivot (p:DirectPivotHost.Control) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def lib (j:TwoFrameLibrary.Base):A:=.inl (TwoDirectSampleFixed.lib j)
def tableOwner:A:=lib .table
def dimOwner (i:Fin 3):A:=if i=0 then lib .zeroR else if i=1 then lib .zeroN else lib .zeroC
def route:B→Option A
  | .request (.row (.packet .source))=>some tableOwner
  | .token (.field i .input)=>some (dimOwner i)
  | _=>none
theorem route_cases {j:B} {k:A} (h:route j=some k):
    (j=DirectPivotHost.table ∧ k=tableOwner) ∨ ∃ i:Fin 3,j=DirectPivotHost.source i ∧ k=dimOwner i:=by
  cases j with
  | token j=>
    cases j with
    | field i j=>
      cases j <;> simp [route,DirectPivotHost.table,DirectTableCell.table,DirectPivotHost.source] at h ⊢
      exact h.symm
  | request j=>cases j with
    | row j=>cases j with
      | packet j=>
        cases j <;> simp [route,DirectPivotHost.table,DirectTableCell.table,DirectPivotHost.source] at h ⊢
        exact h.symm
      | _=>simp [route] at h
    | _=>simp [route] at h
  | _=>simp [route] at h
theorem dim_inj:Function.Injective dimOwner:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h
theorem table_ne_dim (i:Fin 3):tableOwner≠dimOwner i:=by
  fin_cases i <;> intro h <;> cases h
theorem route_inj {i j:B} {k:A} (hi:route i=some k) (hj:route j=some k):i=j:=by
  rcases route_cases hi with ⟨rfl,ha⟩|⟨a,rfl,ha⟩ <;>
    rcases route_cases hj with ⟨rfl,hb⟩|⟨b,rfl,hb⟩
  · rfl
  · exact (table_ne_dim b (ha.symm.trans hb)).elim
  · exact (table_ne_dim a (hb.symm.trans ha)).elim
  · rw [dim_inj (ha.symm.trans hb)]
def sampleLayout:Layout TwoDirectSampleFixed.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def pivotSlot (j:B):Bank:=match route j with | none=>.inr j | some k=>.inl k
def pivotLayout:Layout DirectPivotHost.Alphabet Alphabet:=
  ⟨⟨pivotSlot,by
    intro i j h
    cases hi:route i <;> cases hj:route j <;> simp [pivotSlot,hi,hj] at h
    · exact h
    · subst_vars;exact route_inj hi hj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .sample p=>relocate sampleLayout Phase.sample (fun _=>.clear) (TwoDirectSampleFixed.machine p)
  | .clear=>.load (fun _=>none) (.goto fun _=>.pivot (.tokens (PivotTokenFields.phaseAt 3 0)))
  | .pivot p=>relocate pivotLayout Phase.pivot (fun _=>.done) (DirectPivotHost.machine p)
  | .done=>.halt
def owners (a:A→List Bool) (b:B→List Bool):Bank→List Bool
  | .inl j=>a j
  | .inr j=>if (route j).isSome then [] else b j
def cfg (q:Option Phase) (r:Register) (a:A→List Bool) (b:B→List Bool):Cfg:=⟨q,r,owners a b⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | sample p=>rw [machine,relocate_calls];exact TwoDirectSampleFixed.calls p
  | pivot p=>rw [machine,relocate_calls];exact (DirectPivotHost.stack_calls p).trans (by decide)
  | _=>decide
variable {N r:ℕ}
def sampleWords (T:TwoTable N r N) (x:Fin N):A→List Bool:=(TwoDirectSampleFixed.output T x).stk
def pivotWords (T:TwoTable N r N) (w:ℕ) (queue:List Bool):B→List Bool:=
  DirectPivotHost.owners (TwoFixedRow.table T) N N r w queue
def input (T:TwoTable N r N) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.sample (.sample (.copy .take)))) none (TwoDirectSampleFixed.input T x).stk (pivotWords T w [])
def middle (T:TwoTable N r N) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.pivot (.tokens (PivotTokenFields.phaseAt 3 0)))) none (sampleWords T x) (pivotWords T w [])
def output (T:TwoTable N r N) (x:Fin N) (w:ℕ) (queue:List Bool):Cfg:=
  cfg none none (sampleWords T x) (pivotWords T w queue)
theorem table_exact (T:TwoTable N r N) (x:Fin N):sampleWords T x tableOwner=TwoFixedRow.table T:=TwoDirectSampleFixed.table_exact T
theorem dims_exact (T:TwoTable N r N) (x:Fin N) (i:Fin 3):sampleWords T x (dimOwner i)=DirectPivotHost.dimensions N N r i:=by
  fin_cases i <;> rfl
theorem pivot_projection (T:TwoTable N r N) (x:Fin N) (w:ℕ) (queue:List Bool):
    project pivotLayout (owners (sampleWords T x) (pivotWords T w queue))=pivotWords T w queue:=by
  funext j
  change (owners _ _ (pivotSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [pivotSlot,h,owners]
  | some k=>
    rcases route_cases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
    · change sampleWords T x tableOwner=_
      exact table_exact T x
    · have e:pivotSlot (DirectPivotHost.source i)=.inl (dimOwner i):=rfl
      rw [e]
      exact dims_exact T x i
theorem sample_stage (X:ℕ) (T:TwoTable N r N) (x:Fin N) (w:ℕ) (hN:0<N) (hr:0<r) (hNX:N≤X) (hrX:r≤X):
    ∃ n≤TwoDirectSampleFixed.clockMax X+1,Ticks (TM2.step machine) n (input T x w) (middle T x w):=by
  obtain ⟨n,hn,h⟩:=TwoDirectSampleFixed.actual X T x hN hr hNX hrX
  have hmax:=TwoDirectSampleFixed.clock_le X T x hNX hrX
  have hr:Related sampleLayout Phase.sample (fun _=>.clear) (TwoDirectSampleFixed.input T x) (input T x w):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((TwoDirectSampleFixed.input T x).stk j).map id=_
    rw [List.map_id]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next sampleLayout Phase.sample (fun _=>.clear)
    TwoDirectSampleFixed.machine machine (fun _=>rfl) h hr
  have e:u=(middle T x w).stk:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j
             change (u (.inl j)).map id=(middle T x w).stk (.inl j) at h
             simpa using h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u
  have h2:Ticks (TM2.step machine) 1 ⟨some .clear,(some false),(middle T x w).stk⟩ (middle T x w):=ticks_one rfl
  exact ⟨n+1,by omega,ticks_join hu h2⟩
theorem pivot_stage (T:TwoTable N r N) (x:Fin N) (w:ℕ) (queue:List Bool) (n:ℕ)
    (h:Ticks (TM2.step DirectPivotHost.machine) n (DirectPivotHost.input (TwoFixedRow.table T) N N r w)
      (DirectPivotHost.output (TwoFixedRow.table T) N N r w queue)):
    Ticks (TM2.step machine) (n+1) (middle T x w) (output T x w queue):=by
  have hr:Related pivotLayout Phase.pivot (fun _=>.done)
    (DirectPivotHost.input (TwoFixedRow.table T) N N r w) (middle T x w):=
    ⟨rfl,rfl,pivot_projection T x w []⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next pivotLayout Phase.pivot (fun _=>.done)
      DirectPivotHost.machine machine (fun _=>rfl) h hr
  have e:u=(output T x w queue).stk:=by
    funext j
    by_cases hj:∃ k,j=pivotSlot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (pivot_projection T x w queue) k
      change (u (pivotSlot k)).map id= _ at h1
      change ((output T x w queue).stk (pivotSlot k)).map id= _ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>rfl
      | inr j=>
        cases h:route j with
        | none=>exact (hj ⟨j,by simp [pivotSlot,h]⟩).elim
        | some k=>simp [output,middle,cfg,owners,h]
  subst u
  exact ticks_join hu (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoDirectSamplePivot
