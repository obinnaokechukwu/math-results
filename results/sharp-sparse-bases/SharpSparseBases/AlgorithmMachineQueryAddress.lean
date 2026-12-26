module
public import SharpSparseBases.AlgorithmMachineQueryReverse
public import SharpSparseBases.AlgorithmMachineCompactKeyClock

/-! Real compact requested-degree address converter and exact scan.
Standalone compact query is flattened, reversed/stripped physically,
then matched against the actual retained flat degree table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.QueryAddress
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | scan (k : AddressScan.Bank) | word | reverse deriving DecidableEq, Repr, Fintype
inductive Phase | flat (p : KeyFlatten.Phase) | rev (p : QueryReverse.Phase) | reset
  | scan (p : AddressScan.Phase) | done deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def flatSlot : KeyFlatten.Bank→Bank | .word=>.word | .rev=>.reverse
def flatLayout : Layout KeyFlatten.Alphabet Alphabet :=
  ⟨⟨flatSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def revSlot : QueryReverse.Bank→Bank | .rev=>.reverse | .query=>.scan .query
def revLayout : Layout QueryReverse.Alphabet Alphabet :=
  ⟨⟨revSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scanLayout : Layout AddressScan.Alphabet Alphabet :=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .flat p=>relocate flatLayout Phase.flat (fun _=>.rev .move) (KeyFlatten.machine p)
  | .rev p=>relocate revLayout Phase.rev (fun _=>.reset) (QueryReverse.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.scan .row)
  | .scan p=>relocate scanLayout Phase.scan (fun _=>.done) (AddressScan.machine p)
  | .done=>.halt
def owners (s : AddressScan.Bank→List Bool) (word reverse : List Bool) : Bank→List Bool
  | .scan k=>s k | .word=>word | .reverse=>reverse
def input (b w : ℕ) (q : Degree) (prev : CoeffTable) : Cfg :=
  ⟨some (.flat .start),none,owners (AddressScan.owners
    (AddressScan.records (AddressScan.degreeWords b prev)) [] (AddressScan.stride w) [] [] [] [])
    (AddressPair.degreeSingle b q) []⟩
def output (b w : ℕ) (q : Degree) (prev : CoeffTable) : Cfg :=
  ⟨none,(AddressScan.output b w q prev).var,owners (AddressScan.output b w q prev).stk [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | flat p=>rw [machine,relocate_calls];exact (KeyFlatten.stack_calls p).trans (by decide)
  | rev p=>rw [machine,relocate_calls];exact (QueryReverse.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact AddressScan.stack_calls p
  | reset | done=>decide

private theorem flatframe {s t : Bank→List Bool} (h : ∀ j,(∀ k,j≠flatLayout.slot k)→t j=s j)
    (k : AddressScan.Bank) : t (.scan k)=s (.scan k) := by apply h;intro j;cases j <;> decide +revert
private theorem revframe {s t : Bank→List Bool} (h : ∀ j,(∀ k,j≠revLayout.slot k)→t j=s j)
    (k : AddressScan.Bank) (hk : k≠.query) : t (.scan k)=s (.scan k) := by
  apply h;intro j;cases j with
  | rev=>decide +revert
  | query=>intro he;exact hk (Bank.scan.inj he)

theorem encoded_query (b w : ℕ) (q : Degree) (prev : CoeffTable)
    (hq : ∀ t∈q,t<2^b)
    (h : ∀ p∈prev,p.1.length=q.length ∧ ∀ t∈p.1,t<2^b) :
    ∃ n≤(3*b+2)*q.length+9+prev.length*(4*(q.length*b)+2*w+7)+5,
      Ticks (TM2.step machine) n (input b w q prev) (output b w q prev) := by
  let start:=input b w q prev
  let query:=AddressScan.encodeDegree b q
  have hf:=KeyFlatten.flatten_record b q [] none
  simp only [List.append_nil] at hf
  have hr : Related flatLayout Phase.flat (fun _=>.rev .move)
      (KeyFlatten.cfg .start none (AddressPair.degreeSingle b q) []) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (flatSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next flatLayout Phase.flat (fun _=>.rev .move)
    KeyFlatten.machine machine (fun _=>rfl) hf hr
  have hp : s .reverse=(true::query).reverse := by
    have hh:=congrFun hsv KeyFlatten.Bank.rev
    change (s .reverse).map id=(true::query).reverse at hh
    simpa using hh
  have hw : s .word=[] := by
    have hh:=congrFun hsv KeyFlatten.Bank.word
    change (s .word).map id=[] at hh
    simpa using hh
  have hrq : s (.scan .query)=[] := flatframe hsf .query
  have hrev:=QueryReverse.encoded_reverse query (some false)
  have hrel' : Related revLayout Phase.rev (fun _=>.reset)
      (QueryReverse.cfg .move (some false) (true::query).reverse [])
      ⟨some (.rev .move),some false,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | rev=>change (s .reverse).map id=_;rw [List.map_id];exact hp
    | query=>change (s (.scan .query)).map id=_;rw [List.map_id];exact hrq
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next revLayout Phase.rev (fun _=>.reset)
    QueryReverse.machine machine (fun _=>rfl) hrev hrel'
  have hquery : t (.scan .query)=query := by
    have hh:=congrFun htv QueryReverse.Bank.query
    change (t (.scan .query)).map id=query at hh
    simpa using hh
  have hreverse : t .reverse=[] := by
    have hh:=congrFun htv QueryReverse.Bank.rev
    change (t .reverse).map id=[] at hh
    simpa using hh
  have hword : t .word=[] := (htf .word (by intro k;cases k <;> decide)).trans hw
  have hreset : TM2.step machine ⟨some .reset,some true,t⟩=some ⟨some (.scan .row),none,t⟩:=rfl
  have hrel'' : Related scanLayout Phase.scan (fun _=>.done)
      (AddressScan.input b w q prev) ⟨some (.scan .row),none,t⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (t (.scan k)).map id=(AddressScan.input b w q prev).stk k
    rw [List.map_id]
    by_cases hk:k=.query
    · subst k;exact hquery
    · rw [revframe htf k hk]
      change s (.scan k)=_
      rw [flatframe hsf k]
      cases k <;> first | rfl | contradiction
  obtain ⟨n,hn,hscan⟩:=AddressScan.encoded_address_halts b w q prev hq h
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next scanLayout Phase.scan (fun _=>.done)
    AddressScan.machine machine (fun _=>rfl) hscan hrel''
  have he : u=(output b w q prev).stk := by
    funext k
    cases k with
    | scan j=>
      have hh:=congrFun huv j
      change (u (.scan j)).map id=(AddressScan.output b w q prev).stk j at hh
      rw [List.map_id] at hh
      exact hh
    | word=>exact (huf .word (by intro k;cases k <;> decide)).trans hword
    | reverse=>exact (huf .reverse (by intro k;cases k <;> decide)).trans hreverse
  have hlast : TM2.step machine ⟨some .done,(AddressScan.output b w q prev).var,u⟩=
      some (output b w q prev) := by rw [he];rfl
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join hs ht) (ticks_one hreset)) hu) (ticks_one hlast)
  refine ⟨_,?_ ,hfin⟩
  dsimp [query]
  rw [AddressScan.encodeDegree_length]
  nlinarith

end SharpSparseBases.Algorithm.Binary.QueryAddress
