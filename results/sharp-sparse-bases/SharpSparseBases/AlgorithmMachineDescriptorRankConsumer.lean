module
public import SharpSparseBases.AlgorithmMachineDescriptorRankStream
import Mathlib.Tactic

/-! Shared physical output bank between the canonical rank-stream
producer and any actual descriptor-family consumer. There is no
separate duplicate tuple wire or free stream movement. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRankConsumer
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
abbrev RB (K:ℕ):=DescriptorRankStream.Bank K
abbrev Bank (K:ℕ) {B:Type} (stream:B):=RB K ⊕ {b:B // b≠stream}
abbrev Alphabet {K:ℕ} {B:Type} {stream:B} (_:Bank K stream):=Bool
abbrev Register:=Option Bool
inductive Phase (K:ℕ) (P:Type) | rank (p:DescriptorRankStream.Phase K) | consume (p:P) | done deriving DecidableEq
abbrev Cfg (K:ℕ) {B:Type} (stream:B) (P:Type):=TM2.Cfg (@Alphabet K B stream) (Phase K P) Register
abbrev Stmt (K:ℕ) {B:Type} (stream:B) (P:Type):=TM2.Stmt (@Alphabet K B stream) (Phase K P) Register
def outBank {K:ℕ}:RB K:=.child .out
def rankLayout (K:ℕ) {B:Type} (stream:B):Layout (@DescriptorRankStream.Alphabet K) (@Alphabet K B stream):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def consumerSlot {K:ℕ} {B:Type} [DecidableEq B] (stream:B) (q:B):Bank K stream:=
  if h:q=stream then .inl outBank else .inr ⟨q,h⟩
theorem slot_inj {K:ℕ} {B:Type} [DecidableEq B] (stream:B):Function.Injective (@consumerSlot K B _ stream):=by
  intro a b h
  by_cases ha:a=stream <;> by_cases hb:b=stream
  · exact ha.trans hb.symm
  · simp [consumerSlot,ha,hb] at h
  · simp [consumerSlot,ha,hb] at h
  · simpa [consumerSlot,ha,hb] using h
def consumerLayout {K:ℕ} {B:Type} [DecidableEq B] (stream:B):Layout (fun _:B=>Bool) (@Alphabet K B stream):=
  ⟨⟨consumerSlot stream,slot_inj stream⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} {B P:Type} [DecidableEq B] (stream:B) (route:Fin K→Fin 4) (start:P)
    (consume:P→TM2.Stmt (fun _:B=>Bool) P Register):Phase K P→Stmt K stream P
  | .rank p=>relocate (rankLayout K stream) Phase.rank (fun _=>.consume start) (DescriptorRankStream.machine route p)
  | .consume p=>relocate (consumerLayout stream) Phase.consume (fun _=>.done) (consume p)
  | .done=>.halt
def owners {K:ℕ} {B:Type} (stream:B) (rs:RB K→List Bool) (cs:B→List Bool):Bank K stream→List Bool
  | .inl q=>rs q | .inr q=>cs q.val
def cfg {K:ℕ} {B P:Type} (stream:B) (p:Phase K P) (rs:RB K→List Bool) (cs:B→List Bool):Cfg K stream P:=⟨some p,none,owners stream rs cs⟩
theorem rank_run {K:ℕ} {B P:Type} [DecidableEq B] (stream:B) (route:Fin K→Fin 4) (start:P)
    (consume:P→TM2.Stmt (fun _:B=>Bool) P Register)
    (a z:DescriptorRankStream.Cfg K) (p:DescriptorRankStream.Phase K) (cs:B→List Bool) (n:ℕ)
    (ha:a.l=some p) (hav:a.var=none) (hz:z.l=none) (hzv:z.var=none)
    (h:Ticks (TM2.step (DescriptorRankStream.machine route)) n a z):
    Ticks (TM2.step (machine stream route start consume)) n
      (cfg stream (.rank p) a.stk cs) (cfg stream (.consume start) z.stk cs):=by
  have hae:a=⟨some p,none,a.stk⟩:=by
    cases a with
    | mk l v stk=>change l=some p at ha;change v=none at hav;subst l;subst v;rfl
  have hze:z=⟨none,none,z.stk⟩:=by
    cases z with
    | mk l v stk=>change l=none at hz;subst l;change v=none at hzv;subst v;rfl
  rw [hae,hze] at h
  have hr:Related (rankLayout K stream) Phase.rank (fun _=>.consume start)
    (⟨some p,none,a.stk⟩:DescriptorRankStream.Cfg K) (cfg stream (.rank p) a.stk cs):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (a.stk q).map id=a.stk q;simp
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (rankLayout K stream) Phase.rank (fun _=>.consume start)
    (DescriptorRankStream.machine route) (machine stream route start consume) (fun _=>rfl) h hr
  have he:s=owners stream z.stk cs:=by
    funext q;cases q with
    | inl q=>have h:=congrFun hp q;change (s (.inl q)).map id=z.stk q at h;simpa [owners] using h
    | inr q=>apply hf;intro r;change Sum.inr q≠Sum.inl r;simp
  rw [he] at hs;exact hs

theorem consume_run {K:ℕ} {B P:Type} [DecidableEq B] (stream:B) (route:Fin K→Fin 4) (start:P)
    (consume:P→TM2.Stmt (fun _:B=>Bool) P Register)
    (rs:RB K→List Bool) (cs:B→List Bool) (z:TM2.Cfg (fun _:B=>Bool) P Register) (n:ℕ)
    (hwire:rs outBank=cs stream) (hz:z.l=none) (hv:z.var=none)
    (h:Ticks (TM2.step consume) n ⟨some start,none,cs⟩ z):
    Ticks (TM2.step (machine stream route start consume)) n (cfg stream (.consume start) rs cs)
      (cfg stream .done (Function.update rs outBank (z.stk stream)) z.stk):=by
  have hze:z=⟨none,none,z.stk⟩:=by
    cases z with
    | mk l v stk=>change l=none at hz;subst l;change v=none at hv;subst v;rfl
  rw [hze] at h
  have hr:Related (consumerLayout stream) Phase.consume (fun _=>.done)
      (⟨some start,none,cs⟩:TM2.Cfg (fun _:B=>Bool) P Register) (cfg stream (.consume start) rs cs):=by
    refine ⟨rfl,rfl,?_⟩
    funext q
    change ((owners stream rs cs (consumerSlot stream q)).map id)=cs q
    rw [List.map_id]
    by_cases h:q=stream
    · subst q;rw [show consumerSlot stream stream=.inl outBank by unfold consumerSlot;rw [dite_eq_left rfl]]
      exact hwire
    · simp [consumerSlot,h,owners]
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (consumerLayout stream) Phase.consume (fun _=>.done)
    consume (machine stream route start consume) (fun _=>rfl) h hr
  have he:s=owners stream (Function.update rs outBank (z.stk stream)) z.stk:=by
    funext q
    cases q with
    | inr b=>
      have h:=congrFun hp b.val
      change (s (consumerSlot stream b.val)).map id=z.stk b.val at h
      rw [List.map_id,show consumerSlot stream b.val=.inr b by unfold consumerSlot;rw [dite_eq_right b.property]] at h
      exact h
    | inl q=>
      by_cases hq:q=outBank
      · subst q;have h:=congrFun hp stream
        change (s (consumerSlot stream stream)).map id=z.stk stream at h
        rw [List.map_id,show consumerSlot stream stream=.inl outBank by unfold consumerSlot;rw [dite_eq_left rfl]] at h
        simpa [owners] using h
      · rw [show owners stream (Function.update rs outBank (z.stk stream)) z.stk (.inl q)=rs q by simp [owners,Function.update_of_ne hq]]
        apply hf
        intro b
        change Sum.inl q≠consumerSlot stream b
        by_cases hb:b=stream <;> simp [consumerSlot,hb,hq]
  rw [he] at hs
  exact hs
def initialRank {K:ℕ} (D:Fin 4→ℕ):DescriptorRankStream.Cfg K:=
  DescriptorRankStream.cfg (some (.init (.copy (.run (LocalRouteCopy.firstPhase K)))))
    (DescriptorRadixInit.child (fun _=>[]) [false]) D
def finalRank {K:ℕ} (route:Fin K→Fin 4) (D:Fin 4→ℕ):DescriptorRankStream.Cfg K:=
  let rad:=fun i=>D (route i)
  let n:=LocalOdometer.capacity (LocalOdometer.initialState rad)
  DescriptorRankStream.cfg none (UnaryTupleLoop.owners (LocalOdometer.iterate (LocalOdometer.initialState rad) n)
    (UnaryTupleLoop.emitN (fun m=>UnaryTupleEmit.payload (LocalOdometer.iterate (LocalOdometer.initialState rad) m).1) 0 n [false])) D
def rankPrice {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (U:ℕ):ℕ:=
  LocalRouteCopy.priceFrom route ⟨0,hK⟩ (DescriptorRadixInit.words D)+1+K+1+
    LocalOdometer.capacity (LocalOdometer.initialState (fun i=>D (route i)))*UnaryTupleLoop.stepBound K U+2
theorem encoded {K:ℕ} {B P:Type} [DecidableEq B] (hK:0<K) (stream:B) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (U:ℕ)
    (hr:∀ i,0<D (route i)) (hU:∀ i,D (route i)≤U)
    (start:P) (consume:P→TM2.Stmt (fun _:B=>Bool) P Register)
    (cs:B→List Bool) (z:TM2.Cfg (fun _:B=>Bool) P Register) (m:ℕ)
    (hw:(finalRank route D).stk outBank=cs stream) (hz:z.l=none) (hv:z.var=none)
    (hc:Ticks (TM2.step consume) m ⟨some start,none,cs⟩ z):
    ∃ n≤rankPrice hK route D U+m,
      Ticks (TM2.step (machine stream route start consume)) n
       (cfg stream (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase K))))) (initialRank D).stk cs)
       (cfg stream .done (Function.update (finalRank route D).stk outBank (z.stk stream)) z.stk):=by
  obtain ⟨n,hn,h⟩:=DescriptorRankStream.encoded hK route D [false] U hr hU
  have h₁:=rank_run stream route start consume (initialRank D) (finalRank route D) _ cs n rfl rfl rfl rfl h
  have h₂:=consume_run stream route start consume (finalRank route D).stk cs z m hw hz hv hc
  exact ⟨n+m,by unfold rankPrice;omega,ticks_join h₁ h₂⟩
end SharpSparseBases.Algorithm.Binary.DescriptorRankConsumer
