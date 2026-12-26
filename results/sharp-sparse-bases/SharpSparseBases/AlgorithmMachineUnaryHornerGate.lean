module
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineLocalUnaryAddress
public import SharpSparseBases.AlgorithmMachineFiniteDrain
import Mathlib.Tactic

/-! A physical fixed-register unary arithmetic gate. Three source
registers are copied, the original Horner machine is executed, and
the result is written directly to one empty register. The two
retained child operand copies are physically drained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryHornerGate
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank (S:ℕ):=FiniteFanout.Bank LocalUnaryAddress.Bank S
abbrev Alphabet {S:ℕ}:Bank S→Type:=FiniteFanout.Alphabet
abbrev Register:=Option Bool
inductive Phase | copy (p:FiniteFanout.Phase 3) | calc (p:LocalUnaryAddress.Phase) | drain (p:FiniteDrain.Phase 2) | done deriving DecidableEq,Fintype
abbrev Stmt (S:ℕ):=TM2.Stmt (@Alphabet S) Phase Register
abbrev Cfg (S:ℕ):=TM2.Cfg (@Alphabet S) Phase Register
def slots :Fin 3→LocalUnaryAddress.Bank:=![.prefix,.radix,.digit]
theorem slots_inj:Function.Injective slots:=by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [slots]
def calcSlot {S:ℕ} (dst:Fin S):LocalUnaryAddress.Bank→Bank S
 | .output=>.source dst | b=>.child b
theorem calcSlot_inj {S:ℕ} (dst:Fin S):Function.Injective (calcSlot dst):=by
  intro a b h;cases a <;> cases b <;> simp_all [calcSlot]
def calcLayout {S:ℕ} (dst:Fin S):Layout LocalUnaryAddress.Alphabet (@Alphabet S):=
  ⟨⟨calcSlot dst,calcSlot_inj dst⟩,fun _=>Equiv.refl Bool⟩
def sameLayout (S:ℕ):Layout (@Alphabet S) (@Alphabet S):=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def drainSlots {S:ℕ}:Fin 2→Bank S:=![.child .radix,.child .digit]
theorem drainSlots_inj {S:ℕ}:Function.Injective (@drainSlots S):=by intro a b h;fin_cases a <;> fin_cases b <;> simp_all [drainSlots]
def machine {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S):Phase→Stmt S
 | .copy p=>relocate (sameLayout S) Phase.copy (fun _=>.calc .outer) (FiniteFanout.machine slots slots_inj route p)
 | .calc p=>relocate (calcLayout dst) Phase.calc (fun _=>.drain (FiniteDrain.start 2)) (LocalUnaryAddress.machine p)
 | .drain p=>relocate (sameLayout S) Phase.drain (fun _=>.done) (FiniteDrain.machine drainSlots p)
 | .done=>.halt
def cfg {S:ℕ} (p:Option Phase) (src:Fin S→List Bool) (child:LocalUnaryAddress.Bank→List Bool):Cfg S:=
  ⟨p,none,FiniteFanout.owners child src⟩
def tok:=LocalUnaryAddress.tokens
def words {S:ℕ} (v:Fin S→ℕ):Fin S→List Bool:=fun q=>tok (v q)
def result {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ):ℕ:=v (route 0)*v (route 1)+v (route 2)
def start:Phase:=.copy (.run (LocalRouteCopy.firstPhase 3))
def setup {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ):LocalUnaryAddress.Bank→List Bool:=
  LocalUnaryAddress.owners (tok (v (route 0))) (tok (v (route 1))) (tok (v (route 2))) [] []
theorem copy_run {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S) (v:Fin S→ℕ):
    Ticks (TM2.step (machine route dst)) (LocalRouteCopy.priceFrom route 0 (words v)+1)
      (cfg (some start) (words v) (fun _=>[]))
      (cfg (some (.calc .outer)) (words v) (setup route v)):=by
  obtain ⟨z,h,hl,hv,hc,hf,hs,hw⟩:=FiniteFanout.encoded_active slots slots_inj route (fun _=>[]) (words v) (by decide : 0<3) (fun _=>rfl)
  have hz:z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hh:TM2.step (FiniteFanout.machine slots slots_inj route) z=some ⟨none,none,z.stk⟩:=by rw [hz];rfl
  have hr:Related (sameLayout S) Phase.copy (fun _=>.calc .outer)
       (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase 3))) none (fun _=>[]) (words v))
       (cfg (some start) (words v) (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (FiniteFanout.owners _ _ b).map id=_;simp [FiniteFanout.cfg]
  obtain ⟨s,ht,hp,_⟩:=halt_to_next (sameLayout S) Phase.copy (fun _=>.calc .outer)
    (FiniteFanout.machine slots slots_inj route) (machine route dst) (fun _=>rfl) (ticks_join h (ticks_one hh)) hr
  have he:s=FiniteFanout.owners (setup route v) (words v):=by
    funext b;have e:=congrFun hp b;change (s b).map id=z.stk b at e;rw [List.map_id] at e;rw [e]
    cases b with
    | source i=>exact hs i
    | work=>exact hw
    | child b=>cases b with
      | «prefix»=>exact hc 0
      | radix=>exact hc 1
      | digit=>exact hc 2
      | scratch=>exact hf _ (by intro j;fin_cases j <;> decide)
      | output=>exact hf _ (by intro j;fin_cases j <;> decide)
  rw [he] at ht;exact ht
def after {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ):LocalUnaryAddress.Bank→List Bool:=
  LocalUnaryAddress.owners [] (tok (v (route 1))) (tok (v (route 2))) [] []
theorem calc_run {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S) (v:Fin S→ℕ) (hz:v dst=0):
    Ticks (TM2.step (machine route dst)) (v (route 0)*(2*v (route 1)+3)+2*v (route 2)+4)
      (cfg (some (.calc .outer)) (words v) (setup route v))
      (cfg (some (.drain (FiniteDrain.start 2))) (words (Function.update v dst (result route v))) (after route v)):=by
  have h:=LocalUnaryAddress.unary_horner (v (route 0)) (v (route 1)) (v (route 2)) [] none
  have hr:Related (calcLayout dst) Phase.calc (fun _=>.drain (FiniteDrain.start 2))
    (LocalUnaryAddress.cfg .outer none (tok (v (route 0))) (tok (v (route 1))) (tok (v (route 2))) [] [])
    (cfg (some (.calc .outer)) (words v) (setup route v)):=by
      refine ⟨rfl,rfl,?_⟩;funext b;cases b <;> simp [project,calcLayout,calcSlot,cfg,FiniteFanout.owners,setup,words,tok,hz,LocalUnaryAddress.tokens,LocalUnaryAddress.cfg,LocalUnaryAddress.owners]
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (calcLayout dst) Phase.calc (fun _=>.drain (FiniteDrain.start 2))
    LocalUnaryAddress.machine (machine route dst) (fun _=>rfl) h hr
  have he:s=FiniteFanout.owners (after route v) (words (Function.update v dst (result route v))):=by
    funext b
    cases b with
    | work=>apply hf;intro q;cases q <;> simp [calcLayout,calcSlot]
    | source j=>
      by_cases hj:j=dst
      · subst j;have e:=congrFun hp LocalUnaryAddress.Bank.output;change (s (.source dst)).map id=_ at e;rw [List.map_id] at e;simpa [FiniteFanout.owners,LocalUnaryAddress.owners,words,result,tok] using e
      · rw [show FiniteFanout.owners (after route v) (words (Function.update v dst (result route v))) (.source j)=words v j by simp [FiniteFanout.owners,words,Function.update_of_ne hj]]
        apply hf;intro q;cases q <;> simp [calcLayout,calcSlot,hj]
    | child b=>cases b with
      | output=>apply hf;intro q;cases q <;> simp [calcLayout,calcSlot]
      | «prefix»=>have e:=congrFun hp LocalUnaryAddress.Bank.prefix;change (s (.child .prefix)).map id=[] at e;simpa [FiniteFanout.owners,after,LocalUnaryAddress.owners] using e
      | radix=>have e:=congrFun hp LocalUnaryAddress.Bank.radix;change (s (.child .radix)).map id=tok (v (route 1)) at e;simpa [FiniteFanout.owners,after,LocalUnaryAddress.owners] using e
      | digit=>have e:=congrFun hp LocalUnaryAddress.Bank.digit;change (s (.child .digit)).map id=tok (v (route 2)) at e;simpa [FiniteFanout.owners,after,LocalUnaryAddress.owners] using e
      | scratch=>have e:=congrFun hp LocalUnaryAddress.Bank.scratch;change (s (.child .scratch)).map id=[] at e;simpa [FiniteFanout.owners,after,LocalUnaryAddress.owners] using e
  rw [he] at ht;exact ht

theorem drain_run {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S) (v:Fin S→ℕ):
    Ticks (TM2.step (machine route dst)) (v (route 1)+v (route 2)+3)
      (cfg (some (.drain (FiniteDrain.start 2))) (words (Function.update v dst (result route v))) (after route v))
      (cfg (some .done) (words (Function.update v dst (result route v))) (fun _=>[])):=by
  let src:=words (Function.update v dst (result route v))
  let stks:=FiniteFanout.owners (after route v) src
  let s1:=Function.update stks (drainSlots (S:=S) 0) []
  let s2:=Function.update s1 (drainSlots (S:=S) 1) []
  have h0:stks (drainSlots 0)=tok (v (route 1)):=rfl
  have h1:s1 (drainSlots 1)=tok (v (route 2)):=by simp [s1,drainSlots,stks,FiniteFanout.owners,after,LocalUnaryAddress.owners]
  have h₀:=FiniteDrain.drain_word drainSlots (0:Fin 2) stks _ h0 none
  have h₁:=FiniteDrain.drain_word drainSlots (1:Fin 2) s1 _ h1 none
  have h₂:TM2.step (FiniteDrain.machine drainSlots) (FiniteDrain.cfg (some ((FiniteDrain.Phase.done : FiniteDrain.Phase 2))) none s2)=some (FiniteDrain.cfg none none s2):=rfl
  have hdone:FiniteDrain.next (1:Fin 2)=.done:=rfl
  have hnext:FiniteDrain.next (0:Fin 2)=.pop 1:=rfl
  rw [hnext] at h₀;rw [hdone] at h₁
  have ht:=ticks_join (ticks_join h₀ h₁) (ticks_one h₂)
  change Ticks _ ((tok (v (route 1))).length+1+((tok (v (route 2))).length+1)+1) (FiniteDrain.cfg (some (FiniteDrain.start 2)) none stks) (FiniteDrain.cfg none none s2) at ht
  have hr:Related (sameLayout S) Phase.drain (fun _=>.done)
    (FiniteDrain.cfg (some (FiniteDrain.start 2)) none stks)
    (cfg (some (.drain (FiniteDrain.start 2))) src (after route v)):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (stks b).map id=stks b;simp
  obtain ⟨s,hs,hp,_⟩:=halt_to_next (sameLayout S) Phase.drain (fun _=>.done)
    (FiniteDrain.machine drainSlots) (machine route dst) (fun _=>rfl) ht hr
  have he:s=FiniteFanout.owners (fun _=>[]) src:=by
    funext b;have e:=congrFun hp b;change (s b).map id=s2 b at e;rw [List.map_id] at e;rw [e]
    cases b with
    | work=>rfl
    | source b=>simp [s2,s1,stks,drainSlots,FiniteFanout.owners]
    | child b=>cases b <;> simp [s2,s1,stks,drainSlots,FiniteFanout.owners,after,LocalUnaryAddress.owners]
  rw [he] at hs
  simp only [tok,LocalUnaryAddress.tokens,List.length_replicate] at hs
  convert hs using 1 <;> first | rfl | omega
def price {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ):ℕ:=
  LocalRouteCopy.priceFrom route 0 (words v)+1+
    (v (route 0)*(2*v (route 1)+3)+2*v (route 2)+4)+(v (route 1)+v (route 2)+3)+1
theorem encoded {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S) (v:Fin S→ℕ) (hz:v dst=0):
    Ticks (TM2.step (machine route dst)) (price route v)
      (cfg (some start) (words v) (fun _=>[]))
      (cfg none (words (Function.update v dst (result route v))) (fun _=>[])):=by
  have h0:=copy_run route dst v
  have h1:=calc_run route dst v hz
  have h2:=drain_run route dst v
  have h3:TM2.step (machine route dst) (cfg (some .done) (words (Function.update v dst (result route v))) (fun _=>[]))=some (cfg none (words (Function.update v dst (result route v))) (fun _=>[])):=rfl
  exact ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)
end SharpSparseBases.Algorithm.Binary.UnaryHornerGate
