module
public import SharpSparseBases.AlgorithmMachinePacket

/-! Actual separate-word sum via paid physical interleaving and the
standard ripple addition machine. Both input words are consumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddPair
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | x | y | work | packet | scratch | out deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | pack (p : Packet.Phase) | add (p : AdditionTM2.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def packSlot : Packet.Bank→Bank
  | .x=>.x | .y=>.y | .work=>.work | .out=>.packet
def packLayout : Layout Packet.Alphabet Alphabet :=
  ⟨⟨packSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def addSlot : AdditionTM2.Bank→Bank
  | .input=>.packet | .acc=>.scratch | .output=>.out
def addLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .pack p=>relocate packLayout Phase.pack (fun _=>.add (.read true)) (Packet.machine p)
  | .add p=>relocate addLayout Phase.add (fun _=>.done) (AdditionTM2.machine p)
  | .done=>.halt
def owners (x y work packet scratch out : List Bool) : ∀ b,List (Alphabet b)
  | .x=>x | .y=>y | .work=>work | .packet=>packet | .scratch=>scratch | .out=>out
def input (w x y : ℕ) (r : Register) : Cfg :=
  ⟨some (.pack .first),r,owners (bits w x) (bits w y) [] [] [] []⟩
def output (w x : ℕ) (r : Register) : Cfg := ⟨none,r,owners [] [] [] [] [] (bits w x)⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | pack p=>rw [machine,relocate_calls];exact Packet.stack_calls p
  | add p=>rw [machine,relocate_calls];exact (AdditionTM2.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded (w x y : ℕ) (h : x+y<2^w) (r : Register) :
    ∃ n≤9*w+7,∃ r',Ticks (TM2.step machine) n (input w x y r) (output w (x+y) r') := by
  let X:=bits w x
  let Y:=bits w y
  let P:=ConditionalMachine.interleave X Y
  have hp:=Packet.packet_run X Y (by simp [X,Y,bits_length]) r
  have hrel : Related packLayout Phase.pack (fun _=>.add (.read true))
      (Packet.cfg (some .first) r X Y [] []) (input w x y r) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((input w x y r).stk (packSlot k)).map id=_
    rw [List.map_id_fun]
    cases k <;> rfl
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next packLayout Phase.pack (fun _=>.add (.read true))
    Packet.machine machine (fun _=>rfl) hp hrel
  have hpack : ∀ k,u (packSlot k)=Packet.owners [] [] [] P k := by
    intro k
    have h:=congrFun hview k
    change (u (packSlot k)).map id=_ at h
    rw [List.map_id_fun] at h
    exact h
  have hscratch:u .scratch=[]:=hframe _ (by intro k e;cases k <;> cases e)
  have hout:u .out=[]:=hframe _ (by intro k e;cases k <;> cases e)
  have ha : Related addLayout Phase.add (fun _=>.done) (AdditionTM2.input P)
      ⟨some (.add (.read true)),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (u (addSlot k)).map id=_
    rw [List.map_id_fun]
    cases k with
    | input=>exact hpack .out
    | acc=>exact hscratch
    | output=>exact hout
  obtain ⟨n,hn,r',ht⟩:=AdditionTM2.encoded_addition w x y h
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next addLayout Phase.add (fun _=>.done)
    AdditionTM2.machine machine (fun _=>rfl) ht ha
  have he:z=(output w (x+y) r').stk := by
    funext k
    cases k with
    | x=>rw [hzFrame _ (by intro k e;cases k <;> cases e)];exact hpack .x
    | y=>rw [hzFrame _ (by intro k e;cases k <;> cases e)];exact hpack .y
    | work=>rw [hzFrame _ (by intro k e;cases k <;> cases e)];exact hpack .work
    | packet=>
      have h:=congrFun hzView AdditionTM2.Bank.input
      change (z .packet).map id=[] at h
      rw [List.map_id_fun] at h
      exact h
    | scratch=>
      have h:=congrFun hzView AdditionTM2.Bank.acc
      change (z .scratch).map id=[] at h
      rw [List.map_id_fun] at h
      exact h
    | out=>
      have h:=congrFun hzView AdditionTM2.Bank.output
      change (z .out).map id=bits w (x+y) at h
      rw [List.map_id_fun] at h
      exact h
  have hh:TM2.step machine ⟨some .done,r',z⟩=some (output w (x+y) r'):=by rw [he];rfl
  refine ⟨4*w+3+n+1,by omega,r',?_⟩
  simp only [X,bits_length] at hu
  exact ticks_join (ticks_join hu hz) (ticks_one hh)

end SharpSparseBases.Algorithm.Binary.AddPair
