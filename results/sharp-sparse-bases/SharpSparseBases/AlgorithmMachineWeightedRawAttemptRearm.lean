module
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptFixed
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptFinite
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedRawAttemptRearm
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=WeightedRawAttempt.Bank
abbrev Alphabet:=WeightedRawAttempt.Alphabet
abbrev Register:=Option Bool
def keep (b:Bank):Bool:=decide (b=.out)
abbrev K:=Fintype.card (FiniteDrain.Scratch keep)
inductive Phase | run (p:WeightedRawAttempt.Phase) | clear (p:FiniteDrain.Phase K) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
 | .run p=>relocate layout Phase.run (fun _=>.clear (FiniteDrain.start K)) (WeightedRawAttempt.machine 1 1 p)
 | .clear p=>relocate layout Phase.clear (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) p)
 | .done=>.halt
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def parked (out:List Bool):Bank→List Bool:=fun b=>if b=.out then out else []
def price (L n C:ℕ):ℕ:=n+Fintype.card Bank*(L+n*C+1)+2
theorem encoded (a z:WeightedRawAttempt.Cfg) (p:WeightedRawAttempt.Phase) (n L C:ℕ)
    (ha:a.l=some p) (hv:a.var=none) (hz:z.l=none)
    (h:Ticks (TM2.step (WeightedRawAttempt.machine 1 1)) n a z)
    (hL:Bounded a.stk L) (hC:∀ p,stackCalls (WeightedRawAttempt.machine 1 1 p)≤C):
    ∃ m≤price L n C,Ticks (TM2.step machine) m (cfg (some (.run p)) none a.stk)
      (cfg none none (parked (z.stk .out))):=by
  have hr:Related layout Phase.run (fun _=>.clear (FiniteDrain.start K)) a (cfg (some (.run p)) none a.stk):=by
    refine ⟨?_,hv.symm,?_⟩
    · change some (.run p)=some (Label Phase.run (fun _=>.clear (FiniteDrain.start K)) a)
      unfold Label;rw [ha]
    · funext b;change (a.stk b).map id=a.stk b;simp
  have hz':z=⟨none,z.var,z.stk⟩:=by cases z;simp_all
  have hh:Ticks (TM2.step (WeightedRawAttempt.machine 1 1)) n a ⟨none,z.var,z.stk⟩:=by rwa [←hz']
  obtain ⟨s,h1,hp,_⟩:=halt_to_next layout Phase.run (fun _=>.clear (FiniteDrain.start K))
    (WeightedRawAttempt.machine 1 1) machine (fun _=>rfl) hh hr
  have he:s=z.stk:=by funext b;have e:=congrFun hp b;change (s b).map id=z.stk b at e;simpa using e
  rw [he] at h1
  obtain ⟨m,hm,b,h2,hb,hvB,hshape⟩:=FiniteDrain.actual_clear_after keep
    (WeightedRawAttempt.machine 1 1) a z n L C h hL hC
  have he':b.stk=parked (z.stk .out):=by
    funext q
    rw [hshape q]
    by_cases hq:q=.out
    · subst q;rfl
    · simp [keep,parked,hq]
  have hB:b=⟨none,none,b.stk⟩:=by
    cases b with
    | mk l v s=>change l=none at hb;change v=none at hvB;subst l;subst v;rfl
  rw [hB,he'] at h2
  have hr':Related layout Phase.clear (fun _=>.done)
    (FiniteDrain.cfg (some (FiniteDrain.start K)) z.var z.stk)
    (cfg (some (.clear (FiniteDrain.start K))) z.var z.stk):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (z.stk b).map id=z.stk b;simp
  obtain ⟨u,hu,hp',_⟩:=halt_to_next layout Phase.clear (fun _=>.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots keep)) machine (fun _=>rfl) h2 hr'
  have hu':u=parked (z.stk .out):=by funext b;have e:=congrFun hp' b;change (u b).map id=_ at e;simpa using e
  rw [hu'] at hu
  have hl:TM2.step machine (cfg (some .done) none (parked (z.stk .out)))=
    some (cfg none none (parked (z.stk .out))):=rfl
  exact ⟨n+m+1,by unfold price;omega,ticks_join (ticks_join h1 hu) (ticks_one hl)⟩
end SharpSparseBases.Algorithm.Binary.WeightedRawAttemptRearm
