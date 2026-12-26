module
public import SharpSparseBases.AlgorithmMachineRawRetire
public import SharpSparseBases.AlgorithmMachineFieldPacket
public import SharpSparseBases.AlgorithmMachineRawScoreClock
public import SharpSparseBases.AlgorithmMachineRunGrowth

/-! Actual repeated raw compact coefficient-score jobs.
The twelve-field source packet contains compact cap/factor/query
data, physical unary widths and term index, and actual numerator
word. The denominator source is retained once and the positive and
negative accumulators are physically separate. Every job reuses real
raw-prep/score workspaces after explicit cleanup. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Bank := RawScore.Bank ⊕ (Bool ⊕ Bool)
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
def accBank (sign : Bool) : Bank := .inr (.inl sign)
def stream : Bank := .inr (.inr false)
def retireTemp : Bank := .inr (.inr true)
def denominatorBank : RawScore.Bank := .inr (.inr (.inr .source))
def runningBank : RawScore.Bank := .inl (ScoreTerm.mulSlot .running)
def resultBank : RawScore.Bank := .inl (ScoreTerm.mulSlot .result)
def rowBank : RawScore.Bank := .inl (.inl (.inl (.inl FactorBridge.rowBank)))
def factorBank : RawScore.Bank := .inl (ScoreTerm.mulSlot (.mul .factor))
def fieldSlot (i : Fin 12) : RawScore.Bank :=
  ![.inr (.inl (.odo .caps)),
    .inr (.inl (.odo (.loop (.serial .source)))),
    .inr (.inl (.odo (.loop (.serial .template)))),
    .inr (.inl (.prep CompactPrep.keysBank)),
    .inr (.inl (.prep (.core .factors))),
    .inr (.inl (.prep CompactPrep.actionBank)),
    .inr (.inl (.prep .queryWord)),
    .inl RawScore.wireBank,
    .inl RawScore.zeroBank,
    .inl (.inr (.inr false)),
    .inr (.inr (.inl (.inl (.inl .multiplier)))),
    .inr (.inr (.inr .index))] i

def retireField (i : Fin 10) : RawScore.Bank :=
  ![rowBank,.inl RawScore.zeroBank,factorBank,
    .inr (.inl (.prep .table)),
    .inr (.inl (.prep CompactPrep.keysBank)),
    .inr (.inl (.prep (.core .factors))),
    .inr (.inl (.prep .queryFlat)),
    .inr (.inl (.odo .caps)),
    .inr (.inl (.odo (.loop (.serial .source)))),
    .inr (.inl (.odo (.loop (.serial .template))))] i

def packetSlot : FieldPacket.Bank→Bank
  | none=>stream | some i=>.inl (fieldSlot i)
def packetLayout : Layout FieldPacket.Alphabet Alphabet :=
  ⟨⟨packetSlot,by
    intro a b h
    cases a with
    | none=>cases b <;> first | rfl | cases h
    | some i=>
      cases b with
      | none=>cases h
      | some j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scoreSlot (s : Bool) (k : RawScore.Bank) : Bank :=
  if k=runningBank then accBank s else .inl k
def scoreLayout (s : Bool) : Layout RawScore.Alphabet Alphabet :=
  ⟨⟨scoreSlot s,by
    intro a b h
    by_cases ha:a=runningBank <;> by_cases hb:b=runningBank <;>
      simp_all [scoreSlot,accBank]⟩,fun _=>Equiv.refl Bool⟩
def retireSlot (s : Bool) : RawRetire.Bank→Bank
  | .retired i=>.inl (retireField i)
  | .result=>.inl resultBank
  | .running=>accBank s
  | .temp=>retireTemp
def retireLayout (s : Bool) : Layout RawRetire.Alphabet Alphabet :=
  ⟨⟨retireSlot s,by
    intro a b h
    cases a with
    | retired i=>
      cases b with
      | retired j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h
      | result=>fin_cases i <;> cases h
      | _=>cases h
    | result=>cases b <;> first | rfl | cases h | (rename_i i;fin_cases i <;> cases h)
    | running=>cases b <;> first | rfl | cases h
    | temp=>cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

inductive Phase | next | sign | load (s : Bool) (p : FieldPacket.Phase) | reset (s : Bool)
  | score (s : Bool) (p : RawScore.Phase) | retire (s : Bool) (p : RawRetire.Phase) | done | error
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def machine : Phase→Stmt
  | .next=>.pop stream (fun _ x=>x) (.goto fun
      | some true=>.sign | some false=>.done | none=>.error)
  | .sign=>.pop stream (fun _ x=>x) (.goto fun
      | some s=>.load s (.marker 0) | none=>.error)
  | .load s p=>relocate packetLayout (Phase.load s) (fun _=>.reset s) (FieldPacket.machine p)
  | .reset s=>.load (fun _=>none) (.goto fun _=>.score s (.prep (.odo (.init .next))))
  | .score s p=>relocate (scoreLayout s) (Phase.score s) (fun _=>.retire s (.clear 0)) (RawScore.machine p)
  | .retire s p=>relocate (retireLayout s) (Phase.retire s) (fun _=>.next) (RawRetire.machine p)
  | .done | .error=>.halt

structure Job where
  caps : Degree
  factors : List Factor
  b : ℕ
  T : ℕ
  W : ℕ
  M : ℕ
  query : Degree
  pad : ℕ
  numerator : ℕ
  index : ℕ
  sign : Bool

def Job.width (j : Job) : ℕ := FactorLoop.commonWidth j.factors j.T j.W
def Job.accWidth (j : Job) : ℕ := j.width+j.pad
def Job.fields (j : Job) : Fin 12→List Bool :=
  ![OdometerInit.capsWire j.caps,[false],bits j.b 0,[false],
    CompactFactor.factorsWire j.b j.width j.factors.reverse,[false,false],
    AddressPair.degreeSingle j.b j.query,[false],List.replicate j.width false,
    List.replicate j.pad false,(bits j.accWidth j.numerator).reverse,List.replicate j.index false]
def Job.wire (j : Job) : List Bool := true::j.sign::FieldPacket.wire j.fields
def otherDen : List ℕ→ℕ→List ℕ
  | [],_=>[]
  | _::xs,0=>xs
  | x::xs,i+1=>x::otherDen xs i
theorem otherDen_split (pre post : List ℕ) (target : ℕ) :
    otherDen (pre++target::post) pre.length=pre++post := by
  induction pre <;> simp [otherDen, *]
def Job.magnitude (j : Job) (ds : List ℕ) := j.numerator*(otherDen ds j.index).prod
def Job.value (j : Job) : ℕ := lookup (coefficientDP j.caps j.factors) j.query
def Job.contribution (j : Job) (ds : List ℕ) := j.magnitude ds*j.value
def Job.Valid (j : Job) (ds : List ℕ) : Prop :=
  (∀ x∈j.caps,x<2^j.b) ∧
  (∀ f∈j.factors,∀ m∈f,m.1.length=j.caps.length ∧ ∀ x∈m.1,x<2^j.b) ∧
  BoundedDegree j.caps j.query ∧
  (∀ f∈j.factors,f.length≤2^j.T) ∧
  (∀ f∈j.factors,∀ m∈f,m.2≤2^j.W) ∧
  (∀ f∈j.factors,f.length≤j.M) ∧
  j.numerator<2^j.accWidth ∧
  (∀ d∈ds,0<d ∧ d<2^j.accWidth) ∧
  j.index<ds.length ∧
  j.magnitude ds<2^j.accWidth

def owners (pos neg den streamBits : List Bool) : ∀ b,List (Alphabet b)
  | .inr (.inl true)=>pos
  | .inr (.inl false)=>neg
  | .inr (.inr false)=>streamBits
  | .inl k=>if k=denominatorBank then den else []
  | _=>[]
def cfg (p : Option Phase) (r : Register) (pos neg den streamBits : List Bool) : Cfg :=
  ⟨p,r,owners pos neg den streamBits⟩
def input (v pos neg : ℕ) (ds : List ℕ) (js : List Job) : Cfg :=
  cfg (some .next) none (bits v pos) (bits v neg) (MultiplierProduct.wire v ds) (js.flatMap Job.wire++[false])
def output (v pos neg : ℕ) (ds : List ℕ) : Cfg :=
  cfg none (some false) (bits v pos) (bits v neg) (MultiplierProduct.wire v ds) []

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | load s p=>rw [machine,relocate_calls];exact (FieldPacket.stack_calls p).trans (by decide)
  | score s p=>rw [machine,relocate_calls];exact RawScore.stack_calls p
  | retire s p=>rw [machine,relocate_calls];exact (RawRetire.stack_calls p).trans (by decide)
  | _=>decide +revert

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
