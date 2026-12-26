module
public import SharpSparseBases.AlgorithmMachinePacket

/-! # Actual multiply-and-accumulate subroutine for a prepared DP term
The multiplier and factor are actual operand owners. Multiplication's
product owner is physically the first adder operand; the running sum is
the other. Their bits are moved into the adder packet, not magically
re-encoded. Multiplication's retained factor remains a separate owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MulAdd
open Turing
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler StackLinker

inductive Bank | mul (b : MultiplicationTM2.Bank) | running | work | addPacket | addScratch | result
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool

inductive Phase
  | mul (p : MultiplicationTM2.Phase)
  | pack (p : Packet.Phase)
  | add (p : AdditionTM2.Phase)
  | done
deriving DecidableEq, Repr

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨Bank.mul,fun _ _ h=>Bank.mul.inj h⟩,fun _=>Equiv.refl Bool⟩
def packSlot : Packet.Bank→Bank
  | .x=>.mul .accumulator | .y=>.running | .work=>.work | .out=>.addPacket
def packLayout : Layout Packet.Alphabet Alphabet :=
  ⟨⟨packSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩
def addSlot : AdditionTM2.Bank→Bank
  | .input=>.addPacket | .acc=>.addScratch | .output=>.result
def addLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .mul p=>relocate mulLayout Phase.mul (fun _=>.pack .first) (MultiplicationTM2.machine p)
  | .pack p=>relocate packLayout Phase.pack (fun _=>.add (.read true)) (Packet.machine p)
  | .add p=>relocate addLayout Phase.add (fun _=>.done) (AdditionTM2.machine p)
  | .done=>.halt

def owners (m : ∀ b,List (MultiplicationTM2.Alphabet b)) (running work packet scratch result : List Bool) :
    ∀ b : Bank,List (Alphabet b)
  | .mul b=>m b | .running=>running | .work=>work
  | .addPacket=>packet | .addScratch=>scratch | .result=>result

def input (w x y a : ℕ) : Cfg :=
  let c := MultiplicationTM2.encodedInput w x y
  ⟨c.l.map Phase.mul,c.var,owners c.stk (bits w a) [] [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | mul p=>
    rw [machine,relocate_calls]
    exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | pack p=>
    rw [machine,relocate_calls]
    exact Packet.stack_calls p
  | add p=>
    rw [machine,relocate_calls]
    exact (AdditionTM2.stack_calls p).trans (by decide)
  | done=>decide

/-- First exact physical phase: source multiplication, running sum untouched. -/
theorem mul_stage (w x y a : ℕ) (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w) :
    ∃ n≤20*w^2+17*w+4,∃ v,∃ s,
      Ticks (TM2.step machine) n (input w x y a) ⟨some (.pack .first),v,s⟩ ∧
      s (.mul .accumulator)=bits w (x*y) ∧ s .running=bits w a ∧
      s .work=[] ∧ s .addPacket=[] ∧ s .addScratch=[] ∧ s .result=[] := by
  obtain ⟨n,hn,v,ht⟩:=MultiplicationTM2.encoded_product w x y hx hy hxy none
  have hr : Related mulLayout Phase.mul (fun _=>.pack .first)
      (MultiplicationTM2.encodedInput w x y) (input w x y a) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    change ((MultiplicationTM2.encodedInput w x y).stk b).map id = _
    simp
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next mulLayout Phase.mul (fun _=>.pack .first)
    MultiplicationTM2.machine machine (fun _=>rfl) ht hr
  refine ⟨n,hn,v,s,hs,?_,?_,?_,?_,?_,?_⟩
  · have he:=congrFun hview MultiplicationTM2.Bank.accumulator
    change (s (.mul .accumulator)).map id=bits w (x*y) at he
    simpa using he
  · exact hframe .running (by intro k; change Bank.running≠Bank.mul k; intro h; cases h)
  · exact hframe .work (by intro k; change Bank.work≠Bank.mul k; intro h; cases h)
  · exact hframe .addPacket (by intro k; change Bank.addPacket≠Bank.mul k; intro h; cases h)
  · exact hframe .addScratch (by intro k; change Bank.addScratch≠Bank.mul k; intro h; cases h)
  · exact hframe .result (by intro k; change Bank.result≠Bank.mul k; intro h; cases h)

theorem multiply_accumulate (w x y a : ℕ) (hx : x<2^w) (hy : y<2^w)
    (h : x*y+a<2^w) :
    ∃ n≤20*w^2+26*w+11, ∃ v s,
      Ticks (TM2.step machine) n (input w x y a) ⟨none,v,s⟩ ∧
      s .result=bits w (x*y+a) := by
  have hxy : x*y<2^w := by omega
  obtain ⟨n,hn,v,s,hm,hp,ha,hw,hpack,hscratch,hres⟩:=mul_stage w x y a hx hy hxy
  let u:=bits w (x*y)
  let z:=bits w a
  let p:=ConditionalMachine.interleave u z
  have hpackRun := Packet.packet_run u z (by simp [u,z,bits_length]) v
  have hre : Related packLayout Phase.pack (fun _=>.add (.read true))
      (Packet.cfg (some .first) v u z [] []) ⟨some (.pack .first),v,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> simp [project,packLayout,packSlot,Packet.cfg,Packet.owners,u,z,hp,ha,hw,hpack]
  obtain ⟨t,ht,hview,hframe⟩:=halt_to_next packLayout Phase.pack (fun _=>.add (.read true))
    Packet.machine machine (fun _=>rfl) hpackRun hre
  have hpacket : t .addPacket=p := by
    have he:=congrFun hview Packet.Bank.out
    simpa [project,packLayout,packSlot,Packet.cfg,Packet.owners,p] using he
  have hsc : t .addScratch=[] := (hframe .addScratch (by intro k;cases k <;> decide)).trans hscratch
  have hres' : t .result=[] := (hframe .result (by intro k;cases k <;> decide)).trans hres
  obtain ⟨m,hm',r,haRun⟩:=AdditionTM2.encoded_addition w (x*y) a h
  have hrel : Related addLayout Phase.add (fun _=>.done)
      (AdditionTM2.input p) ⟨some (.add (.read true)),none,t⟩ := by
    rw [AdditionTM2.input_eq]
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> simp [project,addLayout,addSlot,AdditionTM2.active,AdditionTM2.bank,
      AdditionMachine.start,hpacket,hsc,hres']
  obtain ⟨s',hs',hv',_⟩:=halt_to_next addLayout Phase.add (fun _=>.done)
    AdditionTM2.machine machine (fun _=>rfl) haRun hrel
  have hfinal : s' .result=bits w (x*y+a) := by
    have he:=congrFun hv' AdditionTM2.Bank.output
    simpa [project,addLayout,addSlot,AdditionTM2.bank] using he
  have hhalt : TM2.step machine ⟨some .done,r,s'⟩=some ⟨none,r,s'⟩ := rfl
  have hfull := ticks_join (ticks_join (ticks_join hm ht) hs') (ConditionalTM2.ticks_one hhalt)
  refine ⟨_,?_,r,s',hfull,hfinal⟩
  simp only [u,bits_length]
  omega

end SharpSparseBases.Algorithm.Binary.MulAdd
