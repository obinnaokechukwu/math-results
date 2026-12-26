module
public import SharpSparseBases.AlgorithmMachineDescriptorRadixInit
public import SharpSparseBases.AlgorithmMachineDescriptorCycleClock
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRankStream
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=DescriptorRadixInit.Bank
abbrev Alphabet {K:ℕ}:Bank K→Type:=DescriptorRadixInit.Alphabet
abbrev Register:=Option Bool
inductive Phase (K:ℕ) | init (p:DescriptorRadixInit.Phase K) | enumerate (p:UnaryTupleLoop.Phase K) | done deriving DecidableEq
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def childLayout (K:ℕ):Layout (@UnaryTupleLoop.Alphabet K) (@Alphabet K):=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def startEnum (K:ℕ):Phase K:=.enumerate (.emit (UnaryTupleEmit.start K))
def machine {K:ℕ} (route:Fin K→Fin 4):Phase K→Stmt K
  | .init p=>relocate (DescriptorRadixInit.layout K) Phase.init (fun _=>startEnum K) (DescriptorRadixInit.machine route p)
  | .enumerate p=>relocate (childLayout K) Phase.enumerate (fun _=>.done) (UnaryTupleLoop.machine p)
  | .done=>.halt
def cfg {K:ℕ} (p:Option (Phase K)) (child:UnaryTupleLoop.Bank K→List Bool) (D:Fin 4→ℕ):Cfg K:=
  ⟨p,none,FiniteFanout.owners child (DescriptorRadixInit.words D)⟩
theorem init_run {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (out:List Bool):
    Ticks (TM2.step (machine route)) (LocalRouteCopy.priceFrom route ⟨0,hK⟩ (DescriptorRadixInit.words D)+1+K+1)
      (cfg (some (.init (.copy (.run (LocalRouteCopy.firstPhase K))))) (DescriptorRadixInit.child (fun _=>[]) out) D)
      (cfg (some (startEnum K)) (UnaryTupleLoop.input (fun i=>D (route i)) out).stk D):=by
  have h:=DescriptorRadixInit.encoded hK route D out
  have hr:Related (DescriptorRadixInit.layout K) Phase.init (fun _=>startEnum K)
      (DescriptorRadixInit.cfg (some (.copy (.run (LocalRouteCopy.firstPhase K)))) (fun _=>[]) D out)
      (cfg (some (.init (.copy (.run (LocalRouteCopy.firstPhase K))))) (DescriptorRadixInit.child (fun _=>[]) out) D):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (FiniteFanout.owners _ _ q).map id=_;simp [DescriptorRadixInit.cfg]
  obtain ⟨s,hs,hp,_⟩:=halt_to_next (DescriptorRadixInit.layout K) Phase.init (fun _=>startEnum K)
    (DescriptorRadixInit.machine route) (machine route) (fun _=>rfl) h hr
  have he:s=FiniteFanout.owners (UnaryTupleLoop.input (fun i=>D (route i)) out).stk (DescriptorRadixInit.words D):=by
    funext q;have h:=congrFun hp q;change (s q).map id=_ at h;rw [List.map_id] at h;exact h
  rw [he] at hs;exact hs
theorem encoded {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (out:List Bool) (U:ℕ)
    (hr:∀ i,0<D (route i)) (hU:∀ i,D (route i)≤U):
    let rad:=fun i=>D (route i)
    let n:=LocalOdometer.capacity (LocalOdometer.initialState rad)
    let f:=fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState rad) m).1
    ∃ t≤LocalRouteCopy.priceFrom route ⟨0,hK⟩ (DescriptorRadixInit.words D)+1+K+1+n*UnaryTupleLoop.stepBound K U+2,
      Ticks (TM2.step (machine route)) t
      (cfg (some (.init (.copy (.run (LocalRouteCopy.firstPhase K))))) (DescriptorRadixInit.child (fun _=>[]) out) D)
      (cfg none (UnaryTupleLoop.owners (LocalOdometer.iterate (LocalOdometer.initialState rad) n) (UnaryTupleLoop.emitN f 0 n out)) D):=by
  intro rad n f
  have hinit:=init_run hK route D out
  obtain ⟨t,ht,h⟩:=UnaryTupleLoop.encoded hK rad hr U hU out
  let childOut:=UnaryTupleLoop.owners (LocalOdometer.iterate (LocalOdometer.initialState rad) n) (UnaryTupleLoop.emitN f 0 n out)
  have hr':Related (childLayout K) Phase.enumerate (fun _=>.done)
      (UnaryTupleLoop.input rad out) (cfg (some (startEnum K)) (UnaryTupleLoop.input rad out).stk D):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change ((UnaryTupleLoop.input rad out).stk q).map id=_;simp
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (childLayout K) Phase.enumerate (fun _=>.done)
    UnaryTupleLoop.machine (machine route) (fun _=>rfl) h hr'
  have he:s=FiniteFanout.owners childOut (DescriptorRadixInit.words D):=by
    funext q;cases q with
    | child b=>have h:=congrFun hp b;change (s (.child b)).map id=childOut b at h;rw [List.map_id] at h;exact h
    | source i=>apply hf;intro b;change FiniteFanout.Bank.source i≠FiniteFanout.Bank.child b;simp
    | work=>apply hf;intro b;change FiniteFanout.Bank.work≠FiniteFanout.Bank.child b;simp
  rw [he] at hs
  have hhalt:TM2.step (machine route) (cfg (some .done) childOut D)=some (cfg none childOut D):=rfl
  change t≤n*UnaryTupleLoop.stepBound K U+1 at ht
  exact ⟨_,by omega,ticks_join (ticks_join hinit hs) (ticks_one hhalt)⟩

def hitRoute : Fin 1→Fin 4:=![0]
def pairRoute : Fin 3→Fin 4:=![0,0,1]
def penaltyRoute : Fin 5→Fin 4:=![2,2,3,3,0]
theorem hit_rad (R C N B:ℕ):(fun i=>DescriptorRadixInit.dim R C N B (hitRoute i))=DescriptorRanks.hitRad R:=by funext i;fin_cases i;rfl
theorem pair_rad (R C N B:ℕ):(fun i=>DescriptorRadixInit.dim R C N B (pairRoute i))=DescriptorRanks.pairedRad R C:=by funext i;fin_cases i <;> rfl
theorem penalty_rad (R C N B:ℕ):(fun i=>DescriptorRadixInit.dim R C N B (penaltyRoute i))=DescriptorRanks.penaltyRad R B N:=by funext i;fin_cases i <;> rfl
end SharpSparseBases.Algorithm.Binary.DescriptorRankStream
