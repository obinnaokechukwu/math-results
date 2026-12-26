module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual finite control integer comparison via ripple borrow. The input
is the same physically interleaved LSB-first packet used by the checked
arithmetic library. No arithmetic evaluation occurs in a TM2 instruction. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Compare
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | input | out
deriving DecidableEq, Repr, Fintype
inductive Phase | left (borrow:Bool) | right (borrow x:Bool) | emit (borrow:Bool) | done | error
deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase := ⟨.left false⟩
abbrev Alphabet (_:Bank):Type := Bool
abbrev Register := Option Bool
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def go (q:Phase) : Stmt := .goto fun _=>q
def machine : Phase→Stmt
  | .left b=>.pop .input (fun _ x=>x) (.goto fun | none=>.emit b | some x=>.right b x)
  | .right b x=>.pop .input (fun _ y=>y) (.goto fun | none=>.error | some y=>.left (cell y x b).2)
  | .emit b=>.push .out (fun _=>!b) (go .done)
  | .done|.error=>.halt

def owners (input out:List Bool) : ∀ k:Bank,List (Alphabet k)
  | .input=>input | .out=>out
def cfg (q:Option Phase) (r:Register) (input out:List Bool) : Cfg := ⟨q,r,owners input out⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤1 := by
  cases q with
  | left b=>cases b <;> decide
  | right b x=>cases b <;> cases x <;> decide
  | emit b=>cases b <;> decide
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem leftStep (b x:Bool) (rest out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.left b)) r (x::rest) out)=some (cfg (some (.right b x)) (some x) rest out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem rightStep (b x y:Bool) (rest out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.right b x)) r (y::rest) out)=some (cfg (some (.left (cell y x b).2)) (some y) rest out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

private theorem leftEnd (b:Bool) (out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.left b)) r [] out)=some (cfg (some (.emit b)) none [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]

set_option linter.unusedSimpArgs false in
private theorem emitStep (b:Bool) (out:List Bool) :
    TM2.step machine (cfg (some (.emit b)) none [] out)=some (cfg (some .done) none [] ((!b)::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem haltStep (out:List Bool) :
    TM2.step machine (cfg (some .done) none [] out)=some (cfg none none [] out) := rfl

theorem pairRun (xs ys:List Bool) (h:xs.length=ys.length) (b:Bool) (out:List Bool) (r:Register) :
    ∃ r',Ticks (TM2.step machine) (2*xs.length)
      (cfg (some (.left b)) r (ConditionalMachine.interleave xs ys) out)
      (cfg (some (.left (subtract ys xs b).2)) r' [] out) := by
  induction xs generalizing ys b r with
  | nil=>
    cases ys with
    | nil=>exact ⟨r,.nil _⟩
    | cons=>simp at h
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      have hl:xs.length=ys.length:=by simpa using h
      obtain ⟨r',hr⟩:=ih ys hl (cell y x b).2 (some y)
      have h1:=ticks_one (leftStep b x (y::ConditionalMachine.interleave xs ys) out r)
      have h2:=ticks_one (rightStep b x y (ConditionalMachine.interleave xs ys) out (some x))
      have ht:=ticks_join (ticks_join h1 h2) hr
      exact ⟨r',by simpa [ConditionalMachine.interleave,subtract,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ht⟩

/-- Borrow from y−x is precisely x>y, including equality and width zero. -/
theorem borrow_le (xs ys:List Bool) (h:xs.length=ys.length) :
    (!(subtract ys xs false).2)=decide (value xs≤value ys) := by
  have hs:=subtract_spec ys xs h.symm false
  have hl:=subtract_length ys xs h.symm false
  have hv:=value_lt (subtract ys xs false).1
  rw [hl] at hv
  cases he:(subtract ys xs false).2 with
  | false=>
    simp [he] at hs
    have hh:value xs≤value ys:=by omega
    simp [hh]
  | true=>
    simp [he] at hs
    have hh:¬value xs≤value ys:=by omega
    simp [hh]

theorem encoded_compare (w x y:ℕ) (hx:x<2^w) (hy:y<2^w) :
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.left false)) none (ConditionalMachine.interleave (bits w x) (bits w y)) [])
      (cfg none none [] [decide (x≤y)]) := by
  obtain ⟨r,hr⟩:=pairRun (bits w x) (bits w y) (by simp [bits_length]) false [] none
  let b:=(subtract (bits w y) (bits w x) false).2
  have h1:=ticks_one (leftEnd b [] r)
  have h2:=ticks_one (emitStep b [])
  have h3:=ticks_one (haltStep [!b])
  have ht:=ticks_join (ticks_join (ticks_join hr h1) h2) h3
  have hb:(!b)=decide (x≤y):=by
    simpa [b,value_bits hx,value_bits hy] using borrow_le (bits w x) (bits w y) (by simp [bits_length])
  rw [hb] at ht
  simpa [bits_length,Nat.add_assoc] using ht

noncomputable def controlSet : Finset Phase := Finset.univ
theorem stack_support : TM2.Supports machine controlSet := by
  classical
  have mem (q:Phase):q∈controlSet:=Finset.mem_univ _
  refine ⟨mem _,fun q _=>?_⟩
  cases q <;> first | trivial | exact fun _=>mem _

theorem finite_control : ∃ S,TM1.Supports (tr machine) S := ⟨_,tr_supports machine stack_support⟩

def tapeInput (packet:List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.input packet)

theorem input_related (packet:List Bool) :
    TrCfg (cfg (some (.left false)) none packet []) (tapeInput packet) := by
  have he : TM2.init Bank.input packet = cfg (some (.left false)) none packet [] := by
    change (⟨_,none,Function.update default Bank.input packet⟩ : Cfg)=_
    unfold cfg
    congr 1
    funext k;cases k <;> rfl
  rw [←he]
  exact trCfg_init (Γ:=Alphabet) (Λ:=Phase) (σ:=Register) Bank.input packet

theorem encoded_one_tape (w x y:ℕ) (hx:x<2^w) (hy:y<2^w) :
    let packet:=ConditionalMachine.interleave (bits w x) (bits w y)
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤(2*w+3)*(8*w+16),
      TrCfg (cfg none none [] [decide (x≤y)]) z ∧ Ticks (TM1.step (tr machine)) t (tapeInput packet) z := by
  intro packet
  have hp:packet.length=2*w := by simp [packet,ConditionalMachine.interleave_length,bits_length]
  have hb:Bounded (cfg (some (.left false)) none packet []).stk (2*w) := by
    intro k
    cases k <;> simp [cfg,owners,hp]
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine (encoded_compare w x y hx hy) (input_related packet) (2*w) 1 hb stack_calls
  refine ⟨z,t,ht.trans ?_,hr,hs⟩
  exact Nat.mul_le_mul_left _ (by omega)

end SharpSparseBases.Algorithm.Binary.Compare
