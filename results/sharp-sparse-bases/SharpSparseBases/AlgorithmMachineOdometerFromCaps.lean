module
public import SharpSparseBases.AlgorithmMachineOdometerLoop
public import SharpSparseBases.AlgorithmMachineOdometerInit

/-! Complete physical key generator from unary capacities (natural order).
The key list is generated, not supplied; original capacity records restored.
The only other initialized banks are the zero width template and marker seeds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OdometerFromCaps
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)

inductive Bank | loop (k : OdometerLoop.Bank) | caps | saved | temp deriving DecidableEq, Repr, Fintype
inductive Phase | init (p : OdometerInit.Phase) | loop (p : OdometerLoop.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def initSlot : OdometerInit.Bank→Bank
  | .caps=>.caps | .saved=>.saved | .temp=>.temp | .out=>.loop (.serial .source)
def initLayout : Layout OdometerInit.Alphabet Alphabet :=
  ⟨⟨initSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def loopLayout : Layout OdometerLoop.Alphabet Alphabet :=
  ⟨⟨Bank.loop,fun _ _ h=>Bank.loop.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .init p=>relocate initLayout Phase.init (fun _=>.loop (.serial .init)) (OdometerInit.machine p)
  | .loop p=>relocate loopLayout Phase.loop (fun _=>.done) (OdometerLoop.machine p)
  | .done=>.halt

def owners (b : ℕ) (caps source out : List Bool) : Bank→List Bool
  | .loop k=>OdometerLoop.owners b source [] out k
  | .caps=>caps | .saved | .temp=>[]
def input (b : ℕ) (caps : Degree) : Cfg :=
  ⟨some (.init .next),none,owners b (OdometerInit.capsWire caps) [false] [false]⟩
def output (b : ℕ) (caps : Degree) : Cfg :=
  ⟨none,none,owners b (OdometerInit.capsWire caps) (Odometer.wire (Odometer.initialDigits caps))
    (CompactRow.keysWire b (degrees caps))⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | init p=>rw [machine,relocate_calls];exact OdometerInit.stack_calls p
  | loop p=>rw [machine,relocate_calls];exact (OdometerLoop.stack_calls p).trans (by decide)
  | done=>decide

private theorem initGet {s : Bank→List Bool} {t : OdometerInit.Bank→List Bool}
    (h : project initLayout s=t) (k : OdometerInit.Bank) : s (initSlot k)=t k := by
  have hh:=congrFun h k;change (s (initSlot k)).map id=t k at hh;simpa using hh
private theorem loopGet {s : Bank→List Bool} {t : OdometerLoop.Bank→List Bool}
    (h : project loopLayout s=t) (k : OdometerLoop.Bank) : s (.loop k)=t k := by
  have hh:=congrFun h k;change (s (.loop k)).map id=t k at hh;simpa using hh

theorem capsWire_length (caps : Degree) : (OdometerInit.capsWire caps).length=caps.sum+2*caps.length+1 := by
  induction caps with
  | nil=>rfl
  | cons c cs ih=>
    have h : OdometerInit.capsWire (c::cs)=OdometerInit.capRecord c++OdometerInit.capsWire cs := by simp [OdometerInit.capsWire,List.append_assoc]
    rw [h,List.length_append,ih]
    simp [OdometerInit.capRecord,Nat.mul_succ]
    omega

def initPrice (caps : Degree) : ℕ := 3*caps.sum+8*caps.length+4

theorem initPrice_eq (caps : Degree) : 2*caps.sum+6*caps.length+(OdometerInit.capsWire caps).length+3=initPrice caps := by
  rw [capsWire_length]
  unfold initPrice
  omega

def totalPrice (b : ℕ) (caps : Degree) : ℕ := initPrice caps+OdometerLoop.enumPrice b caps+1

theorem encoded_keys_from_caps (b : ℕ) (caps : Degree) (hc : ∀ c∈caps,c<2^b) :
    ∃ n≤totalPrice b caps,Ticks (TM2.step machine) n (input b caps) (output b caps) := by
  let capWord:=OdometerInit.capsWire caps
  let state:=Odometer.wire (Odometer.initialDigits caps)
  let keyWord:=CompactRow.keysWire b (degrees caps)
  have hi:=OdometerInit.encoded_init caps
  rw [initPrice_eq] at hi
  have hrel : Related initLayout Phase.init (fun _=>.loop (.serial .init)) (OdometerInit.input caps) (input b caps) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners b capWord [false] [false]) (initSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next initLayout Phase.init (fun _=>.loop (.serial .init))
    OdometerInit.machine machine (fun _=>rfl) hi hrel
  have heq : s=owners b capWord state [false] := by
    funext k
    cases k with
    | caps=>exact initGet hsv .caps
    | saved=>exact initGet hsv .saved
    | temp=>exact initGet hsv .temp
    | loop j=>cases j with
      | serial t=>cases t with
        | source=>exact initGet hsv .out
        | saved | used | template | copyWork | word | incWork | degree | coordWork | recordWork | keys=>
          apply hsf;intro k;cases k <;> decide
      | work | final=>apply hsf;intro k;cases k <;> decide
  subst s
  obtain ⟨n,hn,ht⟩:=OdometerLoop.encoded_keys b caps hc
  have hr : Related loopLayout Phase.loop (fun _=>.done)
      (OdometerLoop.input b caps) ⟨some (.loop (.serial .init)),none,owners b capWord state [false]⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners b capWord state [false]) (.loop k)).map id=_
    rw [List.map_id];rfl
  obtain ⟨t,ht',htv,htf⟩:=halt_to_next loopLayout Phase.loop (fun _=>.done)
    OdometerLoop.machine machine (fun _=>rfl) ht hr
  have heq' : t=owners b capWord state keyWord := by
    funext k
    cases k with
    | loop j=>exact loopGet htv j
    | caps | saved | temp=>apply htf;intro j;cases j <;> decide +revert
  subst t
  have hl : TM2.step machine ⟨some .done,none,owners b capWord state keyWord⟩=some (output b caps):=rfl
  refine ⟨initPrice caps+n+1,by unfold totalPrice;omega,?_⟩
  exact ticks_join (ticks_join hs ht') (ticks_one hl)

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

instance : Inhabited Phase := ⟨.init .next⟩
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputWidth (b : ℕ) (caps : Degree) : ℕ := caps.sum+2*caps.length+b+3
theorem physical_input_bound (b : ℕ) (caps : Degree) : Bounded (input b caps).stk (inputWidth b caps) := by
  intro k
  cases k with
  | caps=>simp [input,owners,inputWidth,capsWire_length];omega
  | saved | temp=>simp [input,owners,inputWidth]
  | loop j=>cases j with
    | work | final=>simp [input,owners,OdometerLoop.owners,inputWidth]
    | serial t=>
      cases t <;> simp [input,owners,OdometerLoop.owners,OdometerSerial.owners,inputWidth,bits_length]
      omega

def ordinaryClock (b : ℕ) (caps : Degree) : ℕ :=
  let n:=totalPrice b caps
  n*(1+4*(2*(inputWidth b caps+4*n)+3))

/-- Actual ordinary single tape from raw unary capacity input, not a supplied
key list. Time polynomial in unary cap size, width and degree count. -/
theorem encoded_keys_one_tape (b : ℕ) (caps : Degree) (hc : ∀ c∈caps,c<2^b) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤ordinaryClock b caps,
      TrCfg (output b caps) z ∧
        Ticks (TM1.step (tr machine)) t (packedTape (inputWidth b caps) (input b caps)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_keys_from_caps b caps hc
  have hB:=physical_input_bound b caps
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hT⟩
  unfold ordinaryClock
  dsimp only
  rw [Nat.mul_comm n 4]
  gcongr

end SharpSparseBases.Algorithm.Binary.OdometerFromCaps
