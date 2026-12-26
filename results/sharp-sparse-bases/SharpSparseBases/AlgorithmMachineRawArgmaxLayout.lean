module
public import SharpSparseBases.AlgorithmMachineScoreToken
public import SharpSparseBases.AlgorithmMachineCrossSumChoose
public import SharpSparseBases.AlgorithmMachineRawScoreLoopPrefix

/-! Physical first maximum over a stream of actual raw score jobs. The
two score/token slots alternate only when a challenger wins. Input
token and raw job prefix are read from the same stream; old score
words remain in their original slots. All score and comparison child
programs share actual stack owners by an injective relocation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000
inductive Bank | raw (b:RawScoreLoop.Bank) | cmp (b:CrossSumChoose.Bank)
  | token (side:Bool) | zero | saved | reverse
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool

def slot (side sign:Bool):CrossSumPreserve.Operand :=
  if side then (if sign then .c else .d) else (if sign then .a else .b)
def flipOperand (side:Bool) (o:CrossSumPreserve.Operand):CrossSumPreserve.Operand :=
  if side then match o with | .a=>.c | .b=>.d | .c=>.a | .d=>.b else o
def scoreBank (side sign:Bool):Bank:=.cmp (.arg (slot side sign))
def streamBank:Bank:=.raw RawScoreLoop.stream
def rawSlot (side:Bool) (b:RawScoreLoop.Bank):Bank :=
  match b with
  | .inr (.inl sign)=>scoreBank side sign
  | _=>.raw b
def rawLayout (side:Bool):Layout RawScoreLoop.Alphabet Alphabet :=
  ⟨⟨rawSlot side,by
    intro a b h
    cases a with
    | inl a=>cases b with
      | inl b=>exact congrArg Sum.inl (Sum.inl.inj (Bank.raw.inj h))
      | inr b=>cases b <;> cases h
    | inr a=>
      cases a with
      | inl a=>
        cases b with
        | inl b=>cases h
        | inr b=>cases b with
          | inl b=>cases side <;> cases a <;> cases b <;> first | rfl | cases h
          | inr b=>cases h
      | inr a=>
        cases b with
        | inl b=>cases h
        | inr b=>cases b with
          | inl b=>cases h
          | inr b=>cases h; rfl⟩,fun _=>Equiv.refl Bool⟩
def cmpSlot (side:Bool):CrossSumChoose.Bank→Bank
  | .arg o=>.cmp (.arg (flipOperand side o))
  | b=>.cmp b
def cmpLayout (side:Bool):Layout CrossSumChoose.Alphabet Alphabet :=
  ⟨⟨cmpSlot side,by intro a b h;cases side <;> cases a <;> cases b <;>
    first | exact Bank.cmp.inj h | cases h | (rename_i x y;cases x <;> cases y <;> first | rfl | cases h)⟩,
    fun _=>Equiv.refl Bool⟩
def tokenSlot (side:Bool):ScoreToken.Bank→Bank
  | .stream=>streamBank | .token=>.token side
def tokenLayout (side:Bool):Layout ScoreToken.Alphabet Alphabet :=
  ⟨⟨tokenSlot side,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (side sign:Bool):CopyWord.Bank→Bank
  | .source=>.zero | .saved=>.saved | .reverseCopy=>.reverse | .forwardCopy=>scoreBank side sign
def copyLayout (side sign:Bool):Layout CopyWord.Alphabet Alphabet :=
  ⟨⟨copySlot side sign,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

inductive Phase | next (side hasOld:Bool) | token (side hasOld:Bool) (p:ScoreToken.Phase)
  | copy (side hasOld sign:Bool) (p:CopyWord.Phase) | scoreReset (side hasOld:Bool)
  | score (side hasOld:Bool) (p:RawScoreLoop.Phase)
  | compareReset (side:Bool) | compare (side:Bool) (p:CrossSumChoose.Phase)
  | retire (side keepOld:Bool) | done (side hasOld:Bool) | halted | error
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def nextSide (side keepOld:Bool):Bool:=if keepOld then side else !side
def machine : Phase→Stmt
  | .next side hasOld=>.pop streamBank (fun _ x=>x) (.goto fun
    | some true=>.token side hasOld .marker | some false=>.done side hasOld | none=>.error)
  | .token side hasOld p=>relocate (tokenLayout side) (Phase.token side hasOld)
      (fun _=>.copy side hasOld true (.read false)) (ScoreToken.machine p)
  | .copy side hasOld sign p=>relocate (copyLayout side sign) (Phase.copy side hasOld sign)
      (fun _=>if sign then .copy side hasOld false (.read false) else .scoreReset side hasOld) (CopyWord.machine p)
  | .scoreReset side hasOld=>.load (fun _=>none) (go (.score side hasOld .next))
  | .score side hasOld p=>relocate (rawLayout side) (Phase.score side hasOld)
      (fun _=>if hasOld then .compareReset side else .next (!side) true) (RawScoreLoop.machine p)
  | .compareReset side=>.load (fun _=>none) (go (.compare side (.compare (.copy .a (.read false)))))
  | .compare side p=>relocate (cmpLayout side) (Phase.compare side) (fun r=>.retire side (r.getD false)) (CrossSumChoose.machine p)
  | .retire side keepOld=>.pop (.token (if keepOld then side else !side)) (fun _ x=>x)
      (.branch Option.isSome (go (.retire side keepOld)) (go (.next (nextSide side keepOld) true)))
  | .done side hasOld=>.load (fun _=>if hasOld then some side else none) (go .halted)
  | .halted | .error=>.halt

def active (p:Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨some p,r,s⟩
def scoreOwners (p0 n0 p1 n1:List Bool):CrossSumChoose.Bank→List Bool :=
  CrossSumPreserve.owners p0 n0 p1 n1 (fun _=>[]) [] []
def owners (z den stream p0 n0 p1 n1 tok0 tok1:List Bool):∀ k:Bank,List (Alphabet k)
  | .raw b=>RawScoreLoop.owners [] [] den stream b
  | .cmp b=>scoreOwners p0 n0 p1 n1 b
  | .token false=>tok0 | .token true=>tok1
  | .zero=>z | .saved | .reverse=>[]
structure Candidate where
  token : List Bool
  jobs : List RawScoreLoop.Job
def Candidate.wire (c:Candidate):List Bool := true::(CoeffLoad.bitField c.token.reverse++c.jobs.flatMap RawScoreLoop.Job.wire++[false])
def wire (cs:List Candidate):List Bool:=cs.flatMap Candidate.wire++[false]
def input (w:ℕ) (ds:List ℕ) (cs:List Candidate):Cfg:=
  active (.next false false) none (owners (bits w 0) (MultiplierProduct.wire w ds) (wire cs) [] [] [] [] [] [])
end SharpSparseBases.Algorithm.Binary.RawArgmax
