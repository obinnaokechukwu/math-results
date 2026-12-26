module
public import SharpSparseBases.AlgorithmMachineDescriptorEmitSource
public import SharpSparseBases.AlgorithmMachineUnaryTupleRead
import Mathlib.Tactic

/-! Physically parse the generated descriptor tuple directly into
the retained source context banks. The raw tuple stream is a distinct
bank, and all persistent data is framed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleLoad
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
abbrev Bank:=Option DescriptorEmitJob.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase (K:ℕ) | read (p:UnaryTupleRead.Phase K) | ready deriving DecidableEq
abbrev Cfg (K:ℕ):=TM2.Cfg Alphabet (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt Alphabet (Phase K) Register
def slot {K:ℕ} (rank:Fin K→Fin 20):UnaryTupleRead.Bank K→Bank
  | .stream=>none
  | .rank i=>some (.source (rank i))
def layout {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank):
    Layout (@UnaryTupleRead.Alphabet K) Alphabet:=
  ⟨⟨slot rank,by
    intro a b h
    cases a <;> cases b <;> simp_all [slot]
    exact hinj h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank):Phase K→Stmt K
  | .read p=>relocate (layout rank hinj) Phase.read (fun _=>.ready) (UnaryTupleRead.machine p)
  | .ready=>.halt
def owners (s:DescriptorEmitJob.Bank→List Bool) (stream:List Bool):Bank→List Bool
  | none=>stream | some b=>s b
def cfg {K:ℕ} (p:Option (Phase K)) (s:DescriptorEmitJob.Bank→List Bool) (stream:List Bool):Cfg K:=
  ⟨p,none,owners s stream⟩
theorem encoded {K:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (x:Fin K→ℕ) (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (U:ℕ)
    (hU:∀ i,x i≤U) (hempty:∀ i,s (.source (rank i))=[]):
    ∃ n≤K*(U+2)+1,∃ z,
      Ticks (TM2.step (machine rank hinj)) n (cfg (some (.read (UnaryTupleRead.start K))) s (UnaryTupleRead.wire x++tail)) z ∧
      z.l=some .ready ∧ z.var=none ∧ z.stk none=tail ∧
      (∀ i,z.stk (some (.source (rank i)))=List.replicate (x i) false) ∧
      (∀ b,(∀ i,b≠.source (rank i))→z.stk (some b)=s b) :=by
  obtain ⟨n,hn,h⟩:=UnaryTupleRead.encoded hK x tail U hU
  have hr:Related (layout rank hinj) Phase.read (fun _=>.ready)
      (UnaryTupleRead.cfg (some (UnaryTupleRead.start K)) none (fun _=>[]) (UnaryTupleRead.wire x++tail))
      (cfg (some (.read (UnaryTupleRead.start K))) s (UnaryTupleRead.wire x++tail)):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;cases q with
    | stream=>simp [project,layout,slot,owners,cfg,UnaryTupleRead.cfg,UnaryTupleRead.owners]
    | rank i=>simp [project,layout,slot,owners,cfg,UnaryTupleRead.cfg,UnaryTupleRead.owners,hempty i]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (layout rank hinj) Phase.read (fun _=>.ready)
    UnaryTupleRead.machine (machine rank hinj) (fun _=>rfl) h hr
  have hout:(∀ q,z (slot rank q)=UnaryTupleRead.owners (fun i=>List.replicate (x i) false) tail q):=by
    intro q
    have h:=congrFun hp q
    change (z (slot rank q)).map id=_ at h
    simpa [UnaryTupleRead.cfg] using h
  refine ⟨n,hn,⟨some .ready,none,z⟩,hz,rfl,rfl,hout .stream,fun i=>hout (.rank i),?_⟩
  intro b hb
  apply hf
  intro q
  cases q with
  | stream=>simp [layout,slot]
  | rank i=>simpa [layout,slot] using hb i

def hitMap (i:Fin 1):Fin 20:=![4] i
def penaltyMap (i:Fin 5):Fin 20:=![4,7,8,9,10] i
def pairedMap (i:Fin 3):Fin 20:=![6,4,5] i
theorem hit_inj:Function.Injective hitMap:=by intro a b _;exact Subsingleton.elim a b
theorem penalty_inj:Function.Injective penaltyMap:=by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [penaltyMap]
theorem paired_inj:Function.Injective pairedMap:=by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [pairedMap]
end SharpSparseBases.Algorithm.Binary.DescriptorTupleLoad
