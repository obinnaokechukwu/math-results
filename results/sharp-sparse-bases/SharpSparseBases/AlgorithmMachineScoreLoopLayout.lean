module
public import SharpSparseBases.AlgorithmMachineAddressScore
public import SharpSparseBases.AlgorithmMachineScoreRetire
public import SharpSparseBases.AlgorithmMachineScorePacket
public import SharpSparseBases.AlgorithmMachineSourceCoefficient

/-! # Physical signed-score controller layouts.
A single fixed bank array holds the actual packet, source address and
coefficient workspaces, and two nonnegative accumulator words.
Only the source running slot is statically relocated to the selected
accumulator. Every other bank stays distinct and is reused after the
actual retirement stage. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Bank := AddressScore.Bank ⊕ (Bool ⊕ Bool)
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
def accBank (sign : Bool) : Bank := .inr (.inl sign)
def stream : Bank := .inr (.inr false)
def retireTemp : Bank := .inr (.inr true)
def running : AddressScore.Bank := .inl (ScoreTerm.mulSlot .running)
def result : AddressScore.Bank := .inl (ScoreTerm.mulSlot .result)
def row : AddressScore.Bank := .inl (.inl (.inl (.inl FactorBridge.rowBank)))
def zero : AddressScore.Bank := .inl (.inl (.inl (.inl .zero)))
def factor : AddressScore.Bank := .inl (ScoreTerm.mulSlot (.mul .factor))
def table : AddressScore.Bank := .inr (some (.scan .table))
def fieldSlot (i : Fin 9) : AddressScore.Bank :=
  ![.inl (.inl (.inl (.inr false))),
    zero,
    .inl (.inl (.inr .skip)),
    .inl (.inl (.inr .width)),
    .inl (.inr (.inr false)),
    .inl (ScoreTerm.mulSlot (.mul .multiplier)),
    .inr none,
    table,
    .inl AddressScore.streamBank] i

def packetSlot : ScorePacket.Bank→Bank
  | none=>stream | some i=>.inl (fieldSlot i)
def packetLayout : Layout ScorePacket.Alphabet Alphabet :=
  ⟨⟨packetSlot,by
    intro a b h
    cases a with
    | none=>cases b <;> first | rfl | cases h
    | some i=>
      cases b with
      | none=>cases h
      | some j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩

def scoreSlot (sign : Bool) (b : AddressScore.Bank) : Bank :=
  if b=running then accBank sign else .inl b
def scoreLayout (sign : Bool) : Layout AddressScore.Alphabet Alphabet :=
  ⟨⟨scoreSlot sign,by
    intro a b h
    by_cases ha:a=running <;> by_cases hb:b=running <;>
      simp_all [scoreSlot,accBank]⟩,fun _=>Equiv.refl Bool⟩
def retireSlot (sign : Bool) : ScoreRetire.Bank→Bank
  | .row=>.inl row | .zero=>.inl zero | .factor=>.inl factor | .table=>.inl table
  | .result=>.inl result | .running=>accBank sign | .temp=>retireTemp
def retireLayout (sign : Bool) : Layout ScoreRetire.Alphabet Alphabet :=
  ⟨⟨retireSlot sign,by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩

inductive Phase
  | next | sign | load (s : Bool) (p : ScorePacket.Phase)
  | reset (s : Bool) | score (s : Bool) (p : AddressScore.Phase)
  | retire (s : Bool) (p : ScoreRetire.Phase) | done | error
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def machine : Phase→Stmt
  | .next=>.pop stream (fun _ x=>x) (.goto fun
      | some true=>.sign | some false=>.done | none=>.error)
  | .sign=>.pop stream (fun _ x=>x) (.goto fun
      | some s=>.load s (.marker 0) | none=>.error)
  | .load s p=>relocate packetLayout (Phase.load s) (fun _=>.reset s) (ScorePacket.machine p)
  | .reset s=>.load (fun _=>none) (.goto fun _=>.score s (.address .next))
  | .score s p=>relocate (scoreLayout s) (Phase.score s)
      (fun _=>.retire s (.clear 0)) (AddressScore.machine p)
  | .retire s p=>relocate (retireLayout s) (Phase.retire s) (fun _=>.next) (ScoreRetire.machine p)
  | .done | .error=>.halt

structure Job where
  caps : Degree
  factors : List Factor
  b : ℕ
  T : ℕ
  W : ℕ
  M : ℕ
  query : Degree
  index : ℕ
  pad : ℕ
  magnitude : ℕ
  sign : Bool
def Job.width (j : Job) : ℕ := FactorLoop.commonWidth j.factors j.T j.W
def Job.accWidth (j : Job) : ℕ := j.width+j.pad
def Job.D (j : Job) : ℕ := (degrees j.caps).length
def Job.offset (j : Job) : ℕ := j.index*j.width
def Job.queue (j : Job) : List Bool :=
  AddressAction.actionsWire j.b j.width (AddressAction.factorActions j.caps j.factors)
def Job.table (j : Job) : List Bool :=
  AddressScan.records (AddressScan.degreeWords j.b (baseTable j.caps))
def Job.fields (j : Job) : Fin 9→List Bool :=
  ![List.replicate j.D false,List.replicate j.width false,List.replicate j.offset false,
    List.replicate j.width false,List.replicate j.pad false,(bits j.accWidth j.magnitude).reverse,
    j.queue,j.table,[false]]
def Job.wire (j : Job) : List Bool := true::j.sign::ScorePacket.wire j.fields
def Job.value (j : Job) : ℕ := lookup (coefficientDP j.caps j.factors) j.query
def Job.contribution (j : Job) : ℕ := j.magnitude*j.value
def Job.Valid (j : Job) : Prop :=
  (∀ x∈j.caps,x<2^j.b) ∧
  (∀ f∈j.factors,∀ m∈f,m.1.length=j.caps.length ∧ ∀ x∈m.1,x<2^j.b) ∧
  (∀ f∈j.factors,f.length≤2^j.T) ∧
  (∀ f∈j.factors,∀ m∈f,m.2≤2^j.W) ∧
  (∀ f∈j.factors,f.length≤j.M) ∧
  CoeffLoop.degreeOffset j.query (degrees j.caps)=some j.index ∧
  j.magnitude<2^j.accWidth

def owners (pos neg streamBits : List Bool) : ∀ b,List (Alphabet b)
  | .inr (.inl true)=>pos
  | .inr (.inl false)=>neg
  | .inr (.inr false)=>streamBits
  | _=>[]
def cfg (p : Option Phase) (r : Register) (pos neg streamBits : List Bool) : Cfg :=
  ⟨p,r,owners pos neg streamBits⟩
def input (v pos neg : ℕ) (js : List Job) : Cfg :=
  cfg (some .next) none (bits v pos) (bits v neg) (js.flatMap Job.wire++[false])
def output (v pos neg : ℕ) : Cfg := cfg none (some false) (bits v pos) (bits v neg) []

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | load s p=>rw [machine,relocate_calls];exact (ScorePacket.stack_calls p).trans (by decide)
  | score s p=>rw [machine,relocate_calls];exact AddressScore.stack_calls p
  | retire s p=>rw [machine,relocate_calls];exact (ScoreRetire.stack_calls p).trans (by decide)
  | _=>decide +revert

end SharpSparseBases.Algorithm.Binary.ScoreLoop
