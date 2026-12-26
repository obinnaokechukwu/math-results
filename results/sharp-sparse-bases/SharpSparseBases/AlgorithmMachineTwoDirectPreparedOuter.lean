module
public import SharpSparseBases.AlgorithmMachineStaticTemplateCopy
public import SharpSparseBases.AlgorithmMachineTwoDirectOuterTape
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData

/-! Actual immutable template creation followed by the direct outer loop.
At ingress all template owners are empty: the frame is copied from
already physically installed scratch banks of the initial host. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectPreparedOuter
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
open TwoDirectRoundRefresh (keep template)
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev H:=TwoDirectRoundHost.Bank
local instance hEq:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance hFinite:Fintype H:=TwoDirectOuter.hFinite
abbrev D:=StaticFrameRefresh.D keep
abbrev Bank:=TwoDirectOuter.Bank D
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (q:StaticTemplateCopy.Phase D) | run (q:TwoDirectOuter.Phase D) | done deriving Fintype
instance :Inhabited Phase:=⟨.done⟩
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copyLayout:Layout (StaticTemplateCopy.Alphabet keep) Alphabet:=
  ⟨⟨TwoDirectOuter.Bank.frame,fun _ _ h=>TwoDirectOuter.Bank.frame.inj h⟩,fun _=>Equiv.refl Bool⟩
def outerLayout:Layout (@TwoDirectOuter.Alphabet D) Alphabet:=
  ⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy q=>relocate copyLayout .copy (fun _=>.run (.head false)) (StaticTemplateCopy.machine keep q)
  | .run q=>relocate outerLayout .run (fun _=>.done) (TwoDirectOuter.machine keep q)
  | .done=>.halt
def input (s:H→List Bool) (fuel row col:List Bool):Cfg:=
  ⟨some (.copy (.run (LocalRouteCopy.firstPhase D))),none,
    TwoDirectOuter.owners s (fun _=>[]) fuel row col⟩
def prepared (s:H→List Bool) (fuel row col:List Bool):Cfg:=
  ⟨some (.run (.head false)),none,TwoDirectOuter.owners s (StaticFrameRefresh.source keep s) fuel row col⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact (StaticTemplateCopy.calls keep q).trans (by decide)
  | run q=>rw [machine,relocate_calls];exact TwoDirectOuter.calls keep q
  | done=>decide
def copyClock (V:ℕ):ℕ:=Fintype.card H*(2*V+4)+3
theorem copy_run (s:H→List Bool) (fuel row col:List Bool) (V:ℕ) (hV:TwoDirectOuter.templateFits keep s V):
    ∃ n≤copyClock V,Ticks (TM2.step machine) n (input s fuel row col) (prepared s fuel row col):=by
  obtain ⟨n,hn,h⟩:=StaticTemplateCopy.encoded keep s V TwoDirectRoundRefresh.hD hV
  have hr:Related copyLayout Phase.copy (fun _=>.run (.head false))
      (StaticTemplateCopy.cfg keep (some (.run (LocalRouteCopy.firstPhase D))) s (fun _=>[]))
      (input s fuel row col):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (FiniteFanout.owners s (fun _=>[]) j).map id=_;exact List.map_id _
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.run (.head false))
    (StaticTemplateCopy.machine keep) machine (fun _=>rfl) h hr
  have e:u=(prepared s fuel row col).stk:=by
    funext j;cases j with
    | frame k=>have hh:=congrFun hp k
               change (u (.frame k)).map id=FiniteFanout.owners s (StaticFrameRefresh.source keep s) k at hh
               simpa [prepared,TwoDirectOuter.owners] using hh
    | _=>exact hf _ (by intro k e;cases e)
  subst u;exact ⟨n,hn,hu⟩
theorem outer_run (s:H→List Bool) (fuel row col:List Bool) (z:TwoDirectOuter.Cfg D) (n:ℕ)
    (h:Ticks (TM2.step (TwoDirectOuter.machine keep)) n
      (TwoDirectOuter.cfg (some (.head false)) none s (StaticFrameRefresh.source keep s) fuel row col) z)
    (hl:z.l=none) (hv:z.var=none):
    Ticks (TM2.step machine) (n+1) (prepared s fuel row col) ⟨none,none,z.stk⟩:=by
  have e:z=⟨none,none,z.stk⟩:=by cases z;congr
  have hz:=h
  rw [e] at hz
  have hr:Related outerLayout Phase.run (fun _=>.done)
    (TwoDirectOuter.cfg (some (.head false)) none s (StaticFrameRefresh.source keep s) fuel row col)
    (prepared s fuel row col):=by
    refine ⟨rfl,rfl,?_⟩;funext j;exact List.map_id _
  obtain ⟨u,hu,hp,_⟩:=halt_to_next outerLayout Phase.run (fun _=>.done)
    (TwoDirectOuter.machine keep) machine (fun _=>rfl) hz hr
  have eu:u=z.stk:=by
    funext j;have hh:=congrFun hp j;change (u j).map id=z.stk j at hh;simpa using hh
  subst u
  exact ticks_join hu (ticks_one rfl)
variable {N C:ℕ}
def clockMax (X w V:ℕ):ℕ:=copyClock V+TwoDirectOuter.loopClock X w V X+1
theorem actual (T:TwoTable N C N) (x:Fin N) (X J w V:ℕ)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hCX:C≤X) (hV:TwoDirectOuter.templateFits keep (template T x w) V)
    (hCorrect:TwoDirectOuter.rearmCorrect keep (template T x w) T x w)
    (hEq:StaticFrameRefresh.source keep (TwoDirectRoundHost.input false T Finset.univ x w emptyGridBox emptyGridBox false).stk=
      StaticFrameRefresh.source keep (template T x w)):
    let s:=(TwoDirectRoundHost.input false T Finset.univ x w emptyGridBox emptyGridBox false).stk
    ∃ n≤clockMax X w V,∃ z:Cfg,
      Ticks (TM2.step machine) n
        (input s (List.replicate C false) (TwoDirectOuter.terminalSeedRow x) (TwoDirectOuter.terminalSeedCol N)) z ∧
      z.l=none ∧ z.var=none ∧ z.stk TwoDirectOuter.bestKey=Recount.sourceRow (order N) (directTwoProgram T x Finset.univ):=by
  intro s
  have hs:TwoDirectOuter.templateFits keep s V:=by
    intro k hk
    obtain ⟨i,rfl⟩:=(FiniteDrain.scratchSlots_exact keep k).mpr hk
    have he:=congrFun hEq i
    change s (StaticFrameRefresh.slots keep i)=template T x w (StaticFrameRefresh.slots keep i) at he
    change (s (StaticFrameRefresh.slots keep i)).length≤V
    rw [he];exact hV _ hk
  let fuel:=List.replicate C false
  let row:=TwoDirectOuter.terminalSeedRow x
  let col:=TwoDirectOuter.terminalSeedCol N
  obtain ⟨m,hm,h1⟩:=copy_run s fuel row col V hs
  obtain ⟨n,hn,z,h2,hl,hvar,hbest⟩:=TwoDirectOuter.run keep (template T x w) X J w V T x hw hwpos hP hNX hCX
    (Nat.zero_lt_of_lt x.isLt) TwoDirectRoundRefresh.hD hV hCorrect C Finset.univ (by simp) false emptyGridBox emptyGridBox false
  have h2':Ticks (TM2.step (TwoDirectOuter.machine keep)) n
      (TwoDirectOuter.cfg (some (.head false)) none s (StaticFrameRefresh.source keep s) fuel row col) z:=by
    rw [hEq];exact h2
  have h3:=outer_run s fuel row col z n h2' hl hvar
  have hn':n≤TwoDirectOuter.loopClock X w V X:=hn.trans (by unfold TwoDirectOuter.loopClock;gcongr)
  refine ⟨m+(n+1),by unfold clockMax;omega,⟨none,none,z.stk⟩,ticks_join h1 h3,rfl,rfl,?_⟩
  change z.stk TwoDirectOuter.bestKey=_
  simpa [TwoDirectOuter.answer,directTwoProgram] using hbest
end
end SharpSparseBases.Algorithm.Binary.TwoDirectPreparedOuter
