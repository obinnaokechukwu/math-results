module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostTape
public import SharpSparseBases.AlgorithmMachineStaticFrameRefresh
public import SharpSparseBases.AlgorithmMachineResidualCheck

/-! Actual direct finite-50 outer controller: pop one fuel token, scan
real residual, generate/recount/ledger/feedback when nonempty, then
charged template refresh on the alternate owner side. At empty positive
fuel compare current; at exhausted fuel compare union fixed empty finish.
The source invariant S.card≤fuel ensures exhaustion implies empty. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectOuter
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev H:=TwoDirectRoundHost.Bank
local instance hEq:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance fEq:DecidableEq TwoDirectRoundHost.F:=TwoDirectRoundHost.fEq
local instance cEq:DecidableEq TwoDirectRoundHost.C:=TwoDirectRoundHost.cEq
local instance lEq:DecidableEq TwoDirectRoundHost.L:=TwoDirectRoundHost.lEq
local instance hFinite:Fintype H:=inferInstance
inductive Bank (D:ℕ) | frame (k:FiniteFanout.Bank H D) | fuel | checkSaved | terminalRow | terminalCol
  deriving DecidableEq,Fintype
abbrev Alphabet {D:ℕ} (_:Bank D):=Bool
abbrev Register:=Option Bool
inductive Phase (D:ℕ) | head (side:Bool) | check (side:Bool) (p:ResidualCheck.Phase)
  | dispatch (side:Bool) | round (side:Bool) (p:TwoDirectRoundHost.Phase)
  | refresh (side:Bool) (p:StaticFrameRefresh.Phase D)
  | terminal (side:Bool) (p:TwoCompletionLedger.Phase) | done
abbrev Cfg (D:ℕ):=TM2.Cfg (@Alphabet D) (Phase D) Register
abbrev Stmt (D:ℕ):=TM2.Stmt (@Alphabet D) (Phase D) Register
def hostLayout (D:ℕ):Layout TwoDirectRoundHost.Alphabet (@Alphabet D):=
  ⟨⟨fun j=>.frame (.child j),fun _ _ h=>FiniteFanout.Bank.child.inj (Bank.frame.inj h)⟩,fun _=>Equiv.refl Bool⟩
def refreshLayout (keep:H→Bool):Layout (StaticFrameRefresh.Alphabet keep) (@Alphabet (StaticFrameRefresh.D keep)):=
  ⟨⟨Bank.frame,fun _ _ h=>Bank.frame.inj h⟩,fun _=>Equiv.refl Bool⟩
def checkSlot (D:ℕ) (side:Bool):ResidualCheck.Bank→Bank D
  | .word=>.frame (.child (.inl (TwoDirectRoundHost.residualKey side)))
  | .saved=>.checkSaved
def checkLayout (D:ℕ) (side:Bool):Layout ResidualCheck.Alphabet (@Alphabet D):=
  ⟨⟨checkSlot D side,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def terminalSlot (D:ℕ) (side:Bool):TwoCompletionLedger.Bank→Bank D
  | .now .current=>.frame (.child (.inl (TwoDirectRoundHost.currentKey side)))
  | .now .row=>.terminalRow
  | .now .col=>.terminalCol
  | j=>.frame (.child (.inr (.inr j)))
def terminalBack (D:ℕ) (_side:Bool):Bank D→TwoCompletionLedger.Bank
  | .terminalRow=>.now .row | .terminalCol=>.now .col
  | .frame (.child (.inl _))=>.now .current
  | .frame (.child (.inr (.inr j)))=>j
  | _=>.rev
theorem terminal_left (D:ℕ) (side:Bool):Function.LeftInverse (terminalBack D side) (terminalSlot D side):=by
  intro j;cases j with
  | now j=>cases j <;> rfl
  | _=>rfl
def terminalLayout (D:ℕ) (side:Bool):Layout TwoCompletionLedger.Alphabet (@Alphabet D):=
  ⟨⟨terminalSlot D side,(terminal_left D side).injective⟩,fun _=>Equiv.refl Bool⟩
def go {D:ℕ} (p:Phase D):Stmt D:=.goto fun _=>p
noncomputable def machine (keep:H→Bool):Phase (StaticFrameRefresh.D keep)→Stmt (StaticFrameRefresh.D keep)
  | .head s=>.pop .fuel (fun _ b=>b) (.branch Option.isSome
      (.load (fun _=>none) (go (.check s (.scan false))))
      (go (.terminal s (.now (.copy 0 .take)))))
  | .check s p=>relocate (checkLayout _ s) (Phase.check s) (fun _=>.dispatch s) (ResidualCheck.machine p)
  | .dispatch s=>.branch (·=some true)
      (.load (fun _=>none) (go (.round s (.gen s (.residual (.copy .rows .take))))))
      (.load (fun _=>none) (go (.terminal s (.now (.copy 3 .take)))))
  | .round s p=>relocate (hostLayout _) (Phase.round s)
      (fun _=>.refresh (!s) (.drain (FiniteDrain.start (StaticFrameRefresh.D keep)))) (TwoDirectRoundHost.machine p)
  | .refresh s p=>relocate (refreshLayout keep) (Phase.refresh s) (fun _=>.head s) (StaticFrameRefresh.machine keep p)
  | .terminal s p=>relocate (terminalLayout _ s) (Phase.terminal s) (fun _=>.done) (TwoCompletionLedger.machine p)
  | .done=>.halt
def owners {D:ℕ} (host:H→List Bool) (src:Fin D→List Bool) (fuel row col:List Bool):Bank D→List Bool
  | .frame j=>FiniteFanout.owners host src j
  | .fuel=>fuel | .terminalRow=>row | .terminalCol=>col | .checkSaved=>[]
def cfg {D:ℕ} (q:Option (Phase D)) (r:Register) (host:H→List Bool) (src:Fin D→List Bool) (fuel row col:List Bool):Cfg D:=
  ⟨q,r,owners host src fuel row col⟩
theorem calls (keep:H→Bool) (p:Phase (StaticFrameRefresh.D keep)):stackCalls (machine keep p)≤5:=by
  cases p with
  | check s p=>rw [machine,relocate_calls];exact (ResidualCheck.stack_calls p).trans (by decide)
  | round s p=>rw [machine,relocate_calls];exact TwoDirectRoundHost.calls p
  | refresh s p=>rw [machine,relocate_calls];exact (StaticFrameRefresh.calls keep p).trans (by decide)
  | terminal s p=>rw [machine,relocate_calls];exact (TwoCompletionLedger.calls p).trans (by decide)
  | _=>simp [machine,go,stackCalls]
set_option linter.unusedSimpArgs false
theorem head_zero (keep:H→Bool) (s:Bool) (host:H→List Bool) (src:Fin (StaticFrameRefresh.D keep)→List Bool) (row col:List Bool):
    Ticks (TM2.step (machine keep)) 1 (cfg (some (.head s)) none host src [] row col)
      (cfg (some (.terminal s (.now (.copy 0 .take)))) none host src [] row col):=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
theorem head_succ (keep:H→Bool) (s:Bool) (host:H→List Bool) (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel row col:List Bool):
    Ticks (TM2.step (machine keep)) 1 (cfg (some (.head s)) none host src (false::fuel) row col)
      (cfg (some (.check s (.scan false))) none host src fuel row col):=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  funext j;cases j <;> rfl
theorem check_run (keep:H→Bool) (s:Bool) (host:H→List Bool) (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel row col:List Bool):
    let mask:=host (.inl (TwoDirectRoundHost.residualKey s))
    Ticks (TM2.step (machine keep)) (2*mask.length+3)
      (cfg (some (.check s (.scan false))) none host src fuel row col)
      (cfg (some (.dispatch s)) (some (mask.any id)) host src fuel row col):=by
  intro mask
  have h:=ResidualCheck.encoded mask
  have hr:Related (checkLayout _ s) (Phase.check s) (fun _=>.dispatch s) (ResidualCheck.cfg (some (.scan false)) none mask [])
      (cfg (some (.check s (.scan false))) none host src fuel row col):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,checkLayout,checkSlot,cfg,owners,FiniteFanout.owners,ResidualCheck.cfg,ResidualCheck.owners,mask]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (checkLayout _ s) (Phase.check s) (fun _=>.dispatch s) ResidualCheck.machine (machine keep) (fun _=>rfl) h hr
  have e:u=owners host src fuel row col:=by
    funext j;by_cases hj:∃ k,j=checkSlot _ s k
    · obtain ⟨k,rfl⟩:=hj
      have h:=congrFun hp k
      cases k
      · change (u (.frame (.child (.inl (TwoDirectRoundHost.residualKey s))))).map id=mask at h
        simpa [checkSlot,owners,FiniteFanout.owners,mask] using h
      · change (u .checkSaved).map id=[] at h
        simpa [checkSlot,owners] using h
    · exact hf j (fun k h=>hj ⟨k,h⟩)
  subst u;exact hu
theorem dispatch (keep:H→Bool) (s pos:Bool) (host:H→List Bool) (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel row col:List Bool):
    Ticks (TM2.step (machine keep)) 1 (cfg (some (.dispatch s)) (some pos) host src fuel row col)
      (cfg (some (if pos then .round s (.gen s (.residual (.copy .rows .take))) else .terminal s (.now (.copy 3 .take)))) none host src fuel row col):=by
  cases pos <;> exact ticks_one rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectOuter
