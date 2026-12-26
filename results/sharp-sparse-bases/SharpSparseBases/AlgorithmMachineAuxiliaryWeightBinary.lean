module
public import SharpSparseBases.AlgorithmMachineAuxiliaryPhysicalVerified
import Mathlib.Tactic

/-! Actual auxiliary integer output in the binary-word ABI consumed by
rational costs. The unary count from the full W pipeline is physically
consumed by the binary increment converter, not re-encoded for free. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryWeightBinary
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | core (k : AuxiliaryWeightMachine.Bank) | word | work
deriving DecidableEq,Repr,Fintype
inductive Phase | core (q:AuxiliaryWeightMachine.Phase) | convert (q:UnaryBinary.Phase) | done
deriving DecidableEq,Repr
noncomputable section
deriving instance Fintype for Phase
end
instance : Inhabited Phase:=⟨.core (.log .reverse)⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def coreLayout:Layout AuxiliaryWeightMachine.Alphabet Alphabet:=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def convertSlot:UnaryBinary.Bank→Bank | .count=>.core (.ratio .count) | .word=>.word | .work=>.work
def convertLayout:Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨convertSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .core q=>relocate coreLayout Phase.core (fun _=>.convert .next) (AuxiliaryWeightMachine.machine q)
  | .convert q=>relocate convertLayout Phase.convert (fun _=>.done) (UnaryBinary.machine q)
  | .done=>.halt
def owners (core:AuxiliaryWeightMachine.Bank→List Bool) (word:List Bool):Bank→List Bool
  | .core k=>core k | .word=>word | .work=>[]
def cfg (q:Option Phase) (r:Register) (core:AuxiliaryWeightMachine.Bank→List Bool) (word:List Bool):Cfg:=⟨q,r,owners core word⟩
def input (w h N m:ℕ):Cfg:=cfg (some (.core (.log .reverse))) none (AuxiliaryWeightMachine.input w h N m).stk (bits w 0)
def cleared (w h N m:ℕ):AuxiliaryWeightMachine.Bank→List Bool:=
  Function.update (AuxiliaryWeightMachine.output w h N m).stk (.ratio .count) []
def output (w h N m:ℕ):Cfg:=cfg none none (cleared w h N m) (bits w (Algorithm.auxiliaryWeight h N m))

theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | core q=>rw [machine,relocate_calls];exact AuxiliaryWeightMachine.stack_calls q
  | convert q=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by decide)
  | done=>decide

theorem coreRun (w h N m:ℕ) (hw:0<w) (hN:N<2^w) (hl:Nat.log 2 N<2^w) (hlp:0<Nat.log 2 N)
    (hm:m<2^w) (hmp:0<m) (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w):
    ∃ t≤AuxiliaryWeightMachine.clock w h N,Ticks (TM2.step machine) t (input w h N m)
      (cfg (some (.convert .next)) none (AuxiliaryWeightMachine.output w h N m).stk (bits w 0)):=by
  obtain ⟨t,ht,hT⟩:=AuxiliaryWeightMachine.encoded_weight w h N m hw hN hl hlp hm hmp ha hb
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next coreLayout Phase.core (fun _=>.convert .next) AuxiliaryWeightMachine.machine machine (fun _=>rfl)
    hT (b:=input w h N m) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:s=owners (AuxiliaryWeightMachine.output w h N m).stk (bits w 0):=by
    funext j
    cases j with
    | core k=>have hh:=congrFun hp k;change List.map id (s (.core k))=_ at hh;rw [List.map_id] at hh;exact hh
    | word=>exact hf _ (fun k h=>by cases h)
    | work=>exact hf _ (fun k h=>by cases h)
  rw [he] at hs
  exact ⟨t,ht,hs⟩

theorem convertRun (w h N m:ℕ) (hW:Algorithm.auxiliaryWeight h N m<2^w):
    Ticks (TM2.step machine) (Algorithm.auxiliaryWeight h N m*(2*w+3)+3)
      (cfg (some (.convert .next)) none (AuxiliaryWeightMachine.output w h N m).stk (bits w 0))
      (output w h N m):=by
  let W:=Algorithm.auxiliaryWeight h N m
  have hT:=UnaryBinary.convert_run w 0 (List.replicate W false) none (by simpa using hW)
  simp only [List.length_replicate,zero_add] at hT
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next convertLayout Phase.convert (fun _=>.done) UnaryBinary.machine machine (fun _=>rfl)
    hT (b:=cfg (some (.convert .next)) none (AuxiliaryWeightMachine.output w h N m).stk (bits w 0)) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have he:s=owners (cleared w h N m) (bits w W):=by
    funext j
    cases j with
    | core k=>
      by_cases hk:k=.ratio .count
      · subst k
        have hh:=congrFun hp UnaryBinary.Bank.count
        change List.map id (s (.core (.ratio .count)))=[] at hh
        rw [List.map_id] at hh
        simpa [owners,cleared] using hh
      · have hh:=hf (.core k) (fun j h=>by cases j <;> first | exact hk (Bank.core.inj h) | cases h)
        change s (.core k)=(AuxiliaryWeightMachine.output w h N m).stk k at hh
        simpa [owners,cleared,Function.update_of_ne hk] using hh
    | word=>
      have hh:=congrFun hp UnaryBinary.Bank.word
      change List.map id (s .word)=_ at hh
      rw [List.map_id] at hh
      exact hh
    | work=>
      have hh:=congrFun hp UnaryBinary.Bank.work
      change List.map id (s .work)=_ at hh
      rw [List.map_id] at hh
      exact hh
  rw [he] at hs
  have hlast : Ticks (TM2.step machine) 1 (cfg (some .done) none (cleared w h N m) (bits w W)) (output w h N m) := ticks_one rfl
  simpa [W,Nat.add_assoc] using ticks_join hs hlast

theorem weight_le_width (w h N m:ℕ) (hw:0<w) (ha:AuxiliaryWeightMachine.num h N<2^w):
    Algorithm.auxiliaryWeight h N m≤w:=by
  have hq:AuxiliaryWeightMachine.num h N/AuxiliaryWeightMachine.den h m<2^w:=
    (Nat.div_le_self _ _).trans_lt ha
  have hl:Nat.log 2 (AuxiliaryWeightMachine.num h N/AuxiliaryWeightMachine.den h m)<w:=
    Nat.log_lt_of_lt_pow' (by omega) hq
  unfold Algorithm.auxiliaryWeight
  change max 1 (Nat.log 2 (AuxiliaryWeightMachine.num h N/AuxiliaryWeightMachine.den h m))≤w
  exact max_le (by omega) hl.le

def price (w h:ℕ):ℕ:=AuxiliaryWeightMachine.polyClock w h+w*(2*w+3)+3

theorem encoded_binary_weight (h N m:ℕ) (hN:2≤N) (hm:0<m):
    let w:=AuxiliaryWeightMachine.width h N m
    ∃ t≤price w h,Ticks (TM2.step machine) t (input w h N m) (output w h N m):=by
  intro w
  obtain ⟨hw,hn,hl,hmb,ha,hb⟩:=AuxiliaryWeightMachine.width_fit h N m
  have hlp:0<Nat.log 2 N:=Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  change 2*AuxiliaryWeightMachine.num h N<2^w at ha
  have hW:=weight_le_width w h N m hw (by omega)
  have hwlt:w<2^w:=Nat.lt_two_pow_self
  obtain ⟨t,ht,h1⟩:=coreRun w h N m hw hn hl hlp hmb hm ha hb
  have h2:=convertRun w h N m (hW.trans_lt hwlt)
  have hc:=AuxiliaryWeightMachine.clock_le w h N hw hn
  have hp:=Nat.mul_le_mul_right (2*w+3) hW
  refine ⟨t+(Algorithm.auxiliaryWeight h N m*(2*w+3)+3),by unfold price;omega,ticks_join h1 h2⟩

theorem input_bound (w h N m:ℕ):Bounded (input w h N m).stk (w+h):=by
  intro k
  cases k with
  | core k=>exact AuxiliaryWeightMachine.input_bound w h N m k
  | word=>simp [input,cfg,owners,bits_length]
  | work=>simp [input,cfg,owners]

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def ordinaryClock (w h:ℕ):ℕ:=let n:=price w h;n*(1+3*(2*(w+h+3*n)+3))
theorem encoded_binary_weight_one_tape (h N m:ℕ) (hN:2≤N) (hm:0<m):
    let w:=AuxiliaryWeightMachine.width h N m
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w h,
      TrCfg (output w h N m) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (w+h) (input w h N m)) z:=by
  intro w
  obtain ⟨n,hn,hT⟩:=encoded_binary_weight h N m hN hm
  change n≤price w h at hn
  have hb:=input_bound w h N m
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 3 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hr,hs⟩
end SharpSparseBases.Algorithm.Binary.AuxiliaryWeightBinary
