module
public import SharpSparseBases.AlgorithmMachineRawPairPacket

/-! Physical source raw term serialization from independent raw exponent
words. Pair stage retains both operands; its real reversed pair bank is
aliased into the serializer. The unary width and reversed coefficient
copy are spent, and the true queue packet is physically prepended. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactTerm
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | pair (k : AddressPair.Bank) | width | coeff | temp | stream
deriving DecidableEq, Repr, Fintype
inductive Phase | pair (p : AddressPair.Phase) | packet (p : RawPairPacket.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def pairLayout : Layout AddressPair.Alphabet Alphabet :=
  ⟨⟨Bank.pair,fun _ _ h=>Bank.pair.inj h⟩,fun _=>Equiv.refl Bool⟩
def packetSlot : RawPairPacket.Bank→Bank
  | .raw=>.pair .rev | .width=>.width | .coeff=>.coeff | .rev=>.temp | .out=>.stream
def packetLayout : Layout RawPairPacket.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .pair p=>relocate pairLayout Phase.pair (fun _=>.packet .start) (AddressPair.machine p)
  | .packet p=>relocate packetLayout Phase.packet (fun _=>.done) (RawPairPacket.machine p)
  | .done=>.halt

def owners (q e width coeff out : List Bool) : Bank→List Bool
  | .pair .q=>q | .pair .e=>e | .width=>width | .coeff=>coeff | .stream=>out | _=>[]

def input (b w : ℕ) (q e : Degree) (c : ℕ) (out : List Bool) : Cfg :=
  ⟨some (.pair .outerQ),none,owners (AddressPair.degreeSingle b q) (AddressPair.degreeSingle b e)
    (List.replicate w false) (bits w c).reverse out⟩

def output (b w : ℕ) (q e : Degree) (c : ℕ) (out : List Bool) : Cfg :=
  ⟨none,none,owners (AddressPair.degreeSingle b q) (AddressPair.degreeSingle b e) [] []
    (AddressQueueLoad.rawTerm (AddressSubtract.degreePairs b q e) w (bits w c)++out)⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | pair p=>rw [machine,relocate_calls];exact AddressPair.stack_calls p
  | packet p=>rw [machine,relocate_calls];exact RawPairPacket.stack_calls p
  | done=>decide

theorem encoded_compact_term (b w : ℕ) (q e : Degree) (c : ℕ) (out : List Bool) (h : q.length=e.length) :
    Ticks (TM2.step machine) ((8*b+8)*q.length+7+
      (3*(AddressSubtract.degreePairs b q e).length+5*w+10)+1)
      (input b w q e c out) (output b w q e c out) := by
  let qword:=AddressPair.degreeSingle b q
  let eword:=AddressPair.degreeSingle b e
  let pair:=AddressSubtract.degreePairs b q e
  let word:=bits w c
  let start:=input b w q e c out
  have h₁:=AddressPair.encoded_pair b q e none h
  have hrel : Related pairLayout Phase.pair (fun _=>.packet .start)
      (AddressPair.cfg .outerQ none qword eword [] [] []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (start.stk (.pair k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next pairLayout Phase.pair (fun _=>.packet .start)
    AddressPair.machine machine (fun _=>rfl) h₁ hrel
  have hq : s (.pair .q)=qword := by
    have hh:=congrFun hsv AddressPair.Bank.q
    change (s (.pair .q)).map id=qword at hh
    simpa using hh
  have he : s (.pair .e)=eword := by
    have hh:=congrFun hsv AddressPair.Bank.e
    change (s (.pair .e)).map id=eword at hh
    simpa using hh
  have hsq : s (.pair .sq)=[] := by
    have hh:=congrFun hsv AddressPair.Bank.sq
    change (s (.pair .sq)).map id=[] at hh
    simpa using hh
  have hse : s (.pair .se)=[] := by
    have hh:=congrFun hsv AddressPair.Bank.se
    change (s (.pair .se)).map id=[] at hh
    simpa using hh
  have hp : s (.pair .rev)=pair.reverse := by
    have hh:=congrFun hsv AddressPair.Bank.rev
    change (s (.pair .rev)).map id=pair.reverse at hh
    simpa using hh
  have hw : s .width=List.replicate w false:=hsf _ (by intro k;cases k <;> decide)
  have hc : s .coeff=word.reverse:=hsf _ (by intro k;cases k <;> decide)
  have htmp : s .temp=[]:=hsf _ (by intro k;cases k <;> decide)
  have hout : s .stream=out:=hsf _ (by intro k;cases k <;> decide)
  have h₂:=RawPairPacket.encoded_rawPacket pair w word out none
  have hrel' : Related packetLayout Phase.packet (fun _=>.done)
      (RawPairPacket.cfg .start none pair.reverse (List.replicate w false) word.reverse [] out)
      ⟨some (.packet .start),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (s (packetSlot k)).map id=_
    rw [List.map_id]
    cases k <;> first | exact hp | exact hw | exact hc | exact htmp | exact hout
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next packetLayout Phase.packet (fun _=>.done)
    RawPairPacket.machine machine (fun _=>rfl) h₂ hrel'
  have hs' : t= (output b w q e c out).stk := by
    funext k
    have hframe (j : AddressPair.Bank) (hj : j≠.rev) :
        t (.pair j)=s (.pair j) := by
      apply htf; intro k; cases k with
      | raw=>intro h;exact hj (Bank.pair.inj h)
      | width | coeff | rev | out=>intro h;cases h
    have hv (k : RawPairPacket.Bank) :
        t (packetSlot k)=(RawPairPacket.owners [] [] [] [] (AddressQueueLoad.rawTerm pair w word++out)) k := by
      have hh:=congrFun htv k
      change (t (packetSlot k)).map id=_ at hh
      simpa using hh
    cases k with
    | pair j =>
      cases j with
      | q=>exact (hframe .q (by decide)).trans hq
      | e=>exact (hframe .e (by decide)).trans he
      | sq=>exact (hframe .sq (by decide)).trans hsq
      | se=>exact (hframe .se (by decide)).trans hse
      | rev=>exact hv .raw
    | width=>exact hv .width
    | coeff=>exact hv .coeff
    | temp=>exact hv .rev
    | stream=>exact hv .out
  have h₃ : TM2.step machine ⟨some .done,none,t⟩=some (output b w q e c out) := by
    rw [show output b w q e c out=⟨none,none,t⟩ by rw [hs'];rfl]
    rfl
  have hfin:=ticks_join (ticks_join hs ht) (ticks_one h₃)
  simp only [word,bits_length] at hfin
  convert hfin using 1
  · ring

end SharpSparseBases.Algorithm.Binary.CompactTerm
