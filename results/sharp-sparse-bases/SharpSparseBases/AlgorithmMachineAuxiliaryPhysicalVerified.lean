module
public import SharpSparseBases.AlgorithmMachineAuxiliaryWeight
public import SharpSparseBases.AlgorithmMachineSparseFallbackSource
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Polynomial ordinary-tape endpoints for the integer auxiliary weight
and binary-size fallback. Input padding is an explicit numerical encoding
width bounded by the logarithms of the supplied sizes. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1
open CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

namespace FixedPower
noncomputable section
deriving instance Fintype for Phase
end
end FixedPower
namespace WordCompare
noncomputable section
deriving instance Fintype for Phase
end
end WordCompare
namespace RatioLog
noncomputable section
deriving instance Fintype for Phase
end
end RatioLog

namespace AuxiliaryWeightMachine
noncomputable section
deriving instance Fintype for Phase
end
instance : Inhabited Phase:=⟨.log .reverse⟩

def width (h N m:ℕ):ℕ:=(h+2)*max (Nat.log 2 N+1) (Nat.log 2 m+1)+2

theorem width_fit (h N m:ℕ) :
    0<width h N m ∧ N<2^(width h N m) ∧ Nat.log 2 N<2^(width h N m) ∧
      m<2^(width h N m) ∧ 2*num h N<2^(width h N m) ∧ den h m<2^(width h N m):=by
  let b:=max (Nat.log 2 N+1) (Nat.log 2 m+1)
  have hb:0<b:=by unfold b;omega
  have hN:N<2^b:=(Nat.lt_pow_succ_log_self (b:=2) (by decide) N).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hm:m<2^b:=(Nat.lt_pow_succ_log_self (b:=2) (by decide) m).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hbl:b≤width h N m:=by
    unfold width
    change b≤(h+2)*b+2
    have hh:=Nat.mul_le_mul_right b (show 1≤h+2 by omega)
    omega
  have hwidth:0<width h N m:=hb.trans_le hbl
  have hn':N<2^(width h N m):=hN.trans_le (Nat.pow_le_pow_right (by decide) hbl)
  have hm':m<2^(width h N m):=hm.trans_le (Nat.pow_le_pow_right (by decide) hbl)
  have hl:Nat.log 2 N<2^(width h N m):=(Nat.log_le_self 2 N).trans_lt hn'
  have hp:num h N≤N^(h+1):=by
    unfold num
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log_le_self 2 N) h)
  have hp':N^(h+1)≤2^(b*(h+1)):=by rw [pow_mul];exact Nat.pow_le_pow_left hN.le _
  have hnum:2*num h N<2^(width h N m):=by
    have hstep:2*num h N≤2^(b*(h+1)+1):=by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (hp.trans hp')
    have hlt:b*(h+1)+1<width h N m:=by
      unfold width
      change b*(h+1)+1<(h+2)*b+2
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm b h]
      omega
    exact hstep.trans_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hlt)
  have hden:den h m<2^(width h N m):=by
    have hstep:den h m≤2^(b*h):=by rw [den,pow_mul];exact Nat.pow_le_pow_left hm.le _
    have hlt:b*h<width h N m:=by
      unfold width
      change b*h<(h+2)*b+2
      rw [Nat.add_mul,Nat.mul_comm b h]
      omega
    exact hstep.trans_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hlt)
  exact ⟨hwidth,hn',hl,hm',hnum,hden⟩

def inputSize (w h:ℕ):ℕ:=w+h
theorem input_bound (w h N m:ℕ):Bounded (input w h N m).stk (inputSize w h):=by
  intro j
  cases j with
  | log k=>cases k <;> simp [input,cfg,owners,BinaryLog.owners,inputSize,bits_length]
  | unaryWork=>simp [input,cfg,owners,inputSize]
  | ratio k=>cases k <;> simp [input,cfg,owners,inputSize]
  | power b k=>
    cases b <;> cases k with
    | inl k=>cases k <;> simp [input,cfg,owners,FixedPower.input,FixedPower.cfg,FixedPower.owners,FixedPower.result,inputSize,bits_length]
    | inr b=>cases b <;> simp [input,cfg,owners,FixedPower.input,FixedPower.cfg,FixedPower.owners,FixedPower.result,inputSize,bits_length]

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def polyClock (w h:ℕ):ℕ:=3*w+4+w*(2*w+3)+2+2*FixedPower.clock w h+((w+1)*RatioLog.hitClock w+4*w+8)
def ordinaryClock (w h:ℕ):ℕ:=let t:=polyClock w h;t*(1+3*(2*(inputSize w h+3*t)+3))

theorem clock_le (w h N:ℕ) (hw:0<w) (hN:N<2^w):clock w h N≤polyClock w h:=by
  have hl:Nat.log 2 N<w:=Nat.log_lt_of_lt_pow' (by omega) hN
  unfold clock polyClock
  have h:=Nat.mul_le_mul_right (2*w+3) hl.le
  omega

theorem encoded_source_weight (h N m:ℕ) (hN:2≤N) (hm:0<m):
    let w:=width h N m
    ∃ t≤polyClock w h,Ticks (TM2.step machine) t (input w h N m) (output w h N m) ∧
      (output w h N m).stk (.ratio .count)=List.replicate (Algorithm.auxiliaryWeight h N m) false:=by
  intro w
  obtain ⟨hw,hn,hl,hmb,ha,hb⟩:=width_fit h N m
  have hlp:0<Nat.log 2 N:=Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  obtain ⟨t,ht,hT⟩:=encoded_weight w h N m hw hn hl hlp hmb hm ha hb
  exact ⟨t,ht.trans (clock_le w h N hw hn),hT,rfl⟩

theorem encoded_source_weight_one_tape (h N m:ℕ) (hN:2≤N) (hm:0<m):
    let w:=width h N m
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w h,
      TrCfg (output w h N m) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize w h) (input w h N m)) z:=by
  intro w
  obtain ⟨n,hn,hT,_⟩:=encoded_source_weight h N m hN hm
  change n≤polyClock w h at hn
  have hb:=input_bound w h N m
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 3 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hr,hs⟩
end AuxiliaryWeightMachine

namespace SparseFallback
noncomputable section
deriving instance Fintype for Phase
end
instance : Inhabited Phase:=⟨.power .initial⟩

def inputSize (w h:ℕ) (rs:List SparseRepresentatives.Request):ℕ:=
  w+2*h+(SparseRepresentatives.inputWire rs).length

theorem input_bound (w h N m:ℕ) (rs:List SparseRepresentatives.Request):
    Bounded (input w h N m rs).stk (inputSize w h rs):=by
  intro j
  cases j with
  | power k=>
    cases k with
    | inl k=>cases k <;> simp [input,cfg,owners,FixedPower.input,FixedPower.cfg,FixedPower.owners,inputSize,bits_length] ; omega
    | inr b=>cases b <;> simp [input,cfg,owners,FixedPower.input,FixedPower.cfg,FixedPower.owners,inputSize,bits_length] <;> omega
  | N=>simp [input,cfg,owners,inputSize,bits_length];omega
  | save b=>simp [input,cfg,owners,inputSize]
  | reps k=>cases k <;> simp [input,cfg,owners,SparseRepresentatives.input,SparseRepresentatives.cfg,SparseRepresentatives.owners,inputSize]

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def ordinaryClock (w h:ℕ) (rs:List SparseRepresentatives.Request):ℕ:=
  let t:=clock w h rs;t*(1+2*(2*(inputSize w h rs+2*t)+3))

theorem encoded_size_only_one_tape (h N:ℕ) (hh:0<h) (rs:List SparseRepresentatives.Request) (hm:0<rs.length):
    let w:=width h N rs.length
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w h rs,
      TrCfg (final (decide (rs.length^(2*h)<N)) w h N rs.length rs) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize w h rs) (input w h N rs.length rs)) z:=by
  intro w
  obtain ⟨n,hn,hT⟩:=encoded_size_only h N hh rs hm
  change n≤clock w h rs at hn
  have hb:=input_bound w h N rs.length rs
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 2 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hr,hs⟩

end SparseFallback
end SharpSparseBases.Algorithm.Binary
