module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleSource
import Mathlib.Tactic

/-! Literal tuple-stream loop: read one record, emit actual source job,
retire rank banks and decrement index, then restart on the unchanged
tail. No free reinitialization or list splice. The per-record physical
cycle witness is supplied and must be instantiated by source family. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleLoop
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=DescriptorTupleEmit.Bank
abbrev Alphabet:=DescriptorTupleEmit.Alphabet
abbrev Register:=Option Bool
inductive Phase (K:ℕ) | check | cycle (p:DescriptorTupleEmit.Phase K) | done deriving DecidableEq
abbrev Cfg (K:ℕ):=TM2.Cfg Alphabet (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt Alphabet (Phase K) Register
def beginCycle (K:ℕ):DescriptorTupleEmit.Phase K:=.load (.read (UnaryTupleRead.start K))
noncomputable def machine {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool):Phase K→Stmt K
  | .check=>.pop none (fun _ x=>x) (.branch (fun r=>r==some true)
      (.push none (fun _=>true) (.load (fun _=>none) (.goto fun _=>.cycle (beginCycle K))))
      (.load (fun _=>none) (.goto fun _=>.done)))
  | .cycle p=>relocate DescriptorTupleEmit.identityLayout Phase.cycle (fun _=>.check) (DescriptorTupleEmit.machine rank hinj mode sgn p)
  | .done=>.halt
def cfg {K:ℕ} (p:Option (Phase K)) (s:DescriptorEmitJob.Bank→List Bool) (stream:List Bool):Cfg K:=
  ⟨p,none,DescriptorTupleLoad.owners s stream⟩
theorem wire_head {K:ℕ} (hK:0<K) (x:Fin K→ℕ):
    ∃ tail,UnaryTupleRead.wire x=true::tail:=by
  unfold UnaryTupleRead.wire
  have h:0<(List.ofFn fun i=>UnaryTupleEmit.field (List.replicate (x i) false)).length:=by simp [hK]
  rw [show (List.ofFn fun i=>UnaryTupleEmit.field (List.replicate (x i) false))=
      (List.ofFn fun i=>UnaryTupleEmit.field (List.replicate (x i) false))[0]::(List.ofFn fun i=>UnaryTupleEmit.field (List.replicate (x i) false)).drop 1 from by
        simpa using (List.drop_eq_getElem_cons (i:=0) h)]
  simp [UnaryTupleEmit.field]
theorem check_step {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool):
    TM2.step (machine rank hinj mode sgn) (cfg (some .check) s (true::tail))=
      some (cfg (some (.cycle (beginCycle K))) s (true::tail)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,DescriptorTupleLoad.owners,Function.update]
theorem one_cycle {K:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (x:Fin K→ℕ) (s z:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorTupleEmit.machine rank hinj mode sgn)) n
      (DescriptorTupleEmit.cfg (some (beginCycle K)) s (UnaryTupleRead.wire x++tail))
      (DescriptorTupleEmit.cfg none z tail)):
    Ticks (TM2.step (machine rank hinj mode sgn)) (n+1)
      (cfg (some .check) s (UnaryTupleRead.wire x++tail)) (cfg (some .check) z tail):=by
  obtain ⟨ts,hs⟩:=wire_head hK x
  have hchk:TM2.step (machine rank hinj mode sgn) (cfg (some .check) s (UnaryTupleRead.wire x++tail))=
      some (cfg (some (.cycle (beginCycle K))) s (UnaryTupleRead.wire x++tail)):=by
    rw [hs];exact check_step rank hinj mode sgn s (ts++tail)
  have hr:Related DescriptorTupleEmit.identityLayout Phase.cycle (fun _=>.check)
      (DescriptorTupleEmit.cfg (some (beginCycle K)) s (UnaryTupleRead.wire x++tail))
      (cfg (some (.cycle (beginCycle K))) s (UnaryTupleRead.wire x++tail)):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (DescriptorTupleLoad.owners _ _ q).map id=_;simp [DescriptorTupleEmit.cfg]
  obtain ⟨u,hu,hp,_⟩:=halt_to_next DescriptorTupleEmit.identityLayout Phase.cycle (fun _=>.check)
    (DescriptorTupleEmit.machine rank hinj mode sgn) (machine rank hinj mode sgn) (fun _=>rfl) h hr
  have he:u=DescriptorTupleLoad.owners z tail:=by
    funext q;have h:=congrFun hp q;change (u q).map id=_ at h;simpa [DescriptorTupleEmit.cfg] using h
  rw [he] at hu
  simpa [cfg,Nat.add_comm] using ticks_join (ticks_one hchk) hu
theorem finish {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool):
    Ticks (TM2.step (machine rank hinj mode sgn)) 2 (cfg (some .check) s (false::tail)) (cfg none s tail):=by
  have h:TM2.step (machine rank hinj mode sgn) (cfg (some .check) s (false::tail))=some (cfg (some .done) s tail):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,DescriptorTupleLoad.owners,Function.update]
    funext q;cases q <;> rfl
  have h':TM2.step (machine rank hinj mode sgn) (cfg (some .done) s tail)=some (cfg none s tail):=rfl
  exact ticks_join (ticks_one h) (ticks_one h')
def wire {K:ℕ} (xs:List (Fin K→ℕ)):List Bool:=xs.flatMap UnaryTupleRead.wire++[false]

/-- One exact repeated stream over actual physical cycle transitions;
source family must furnish the concrete invariant and bound T. -/
theorem encoded_loop {K:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (mode:TokenTagStream.Mode) (sgn:Bool)
    (xs:List (Fin K→ℕ)) (s:DescriptorEmitJob.Bank→List Bool)
    (states:List (Fin K→ℕ)→DescriptorEmitJob.Bank→List Bool) (T:ℕ)
    (hstart:states xs=s)
    (hcycle:∀ (x:Fin K→ℕ) (rest:List (Fin K→ℕ)),
      x::rest <:+ xs→∃ n≤T,Ticks (TM2.step (DescriptorTupleEmit.machine rank hinj mode sgn)) n
        (DescriptorTupleEmit.cfg (some (beginCycle K)) (states (x::rest)) (UnaryTupleRead.wire x++wire rest))
        (DescriptorTupleEmit.cfg none (states rest) (wire rest))):
    ∃ n≤xs.length*(T+1)+2,
      Ticks (TM2.step (machine rank hinj mode sgn)) n (cfg (some .check) s (wire xs)) (cfg none (states []) []) :=by
  subst s
  induction xs with
  | nil=>exact ⟨2,by simp,finish rank hinj mode sgn (states []) []⟩
  | cons x rest ih=>
    obtain ⟨n,hn,h⟩:=hcycle x rest (List.suffix_rfl)
    obtain ⟨m,hm,hrest⟩:=ih (fun y ys h=>hcycle y ys (h.trans (List.suffix_cons _ _)))
    have h₁:=one_cycle hK rank hinj mode sgn x (states (x::rest)) (states rest) (wire rest) n h
    refine ⟨n+1+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · simpa [wire,List.flatMap_cons,List.append_assoc] using ticks_join h₁ hrest
end SharpSparseBases.Algorithm.Binary.DescriptorTupleLoop
