module
public import SharpSparseBases.AlgorithmMachineAuxiliaryWeightBinary
public import SharpSparseBases.AlgorithmMachineSparseFallbackSource
import Mathlib.Tactic

/-! One actual padded raw word width sufficient simultaneously for
the size comparison and auxiliary weight computation. No exact arithmetic
value is inserted into the physical input; the width is a representation
choice, polynomial in original binary size at fixed h. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawWidth
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler

def width (h N m:ℕ):ℕ:=max (SparseFallback.width h N m) (AuxiliaryWeightMachine.width h N m)

theorem width_fit (h N m:ℕ) (hh:0<h):
    0<width h N m ∧ N<2^(width h N m) ∧ m<2^(width h N m) ∧
      m^(2*h)<2^(width h N m) ∧ Nat.log 2 N<2^(width h N m) ∧
      2*AuxiliaryWeightMachine.num h N<2^(width h N m) ∧ AuxiliaryWeightMachine.den h m<2^(width h N m):=by
  obtain ⟨hw,hN,hm,hp⟩:=SparseFallback.width_fit h N m hh
  obtain ⟨_,_,hl,_,ha,hb⟩:=AuxiliaryWeightMachine.width_fit h N m
  have hs:SparseFallback.width h N m≤width h N m:=le_max_left _ _
  have ht:AuxiliaryWeightMachine.width h N m≤width h N m:=le_max_right _ _
  have Hs:(2:ℕ)^(SparseFallback.width h N m)≤2^(width h N m):=Nat.pow_le_pow_right (by decide) hs
  have Ht:(2:ℕ)^(AuxiliaryWeightMachine.width h N m)≤2^(width h N m):=Nat.pow_le_pow_right (by decide) ht
  exact ⟨hw.trans_le hs,hN.trans_le Hs,hm.trans_le Hs,hp.trans_le Hs,hl.trans_le Ht,ha.trans_le Ht,hb.trans_le Ht⟩

theorem encoded_weight_at_width (w h N m:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (hm:0<m) (hmb:m<2^w) (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w):
    ∃ t≤AuxiliaryWeightBinary.price w h,Ticks (Turing.TM2.step AuxiliaryWeightBinary.machine) t
      (AuxiliaryWeightBinary.input w h N m) (AuxiliaryWeightBinary.output w h N m):=by
  have hlp:0<Nat.log 2 N:=Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hW:=AuxiliaryWeightBinary.weight_le_width w h N m hw (by omega)
  have hwlt:w<2^w:=Nat.lt_two_pow_self
  obtain ⟨t,ht,h1⟩:=AuxiliaryWeightBinary.coreRun w h N m hw hn hl hlp hmb hm ha hb
  have h2:=AuxiliaryWeightBinary.convertRun w h N m (hW.trans_lt hwlt)
  have hc:=AuxiliaryWeightMachine.clock_le w h N hw hn
  have hp:=Nat.mul_le_mul_right (2*w+3) hW
  refine ⟨t+(Algorithm.auxiliaryWeight h N m*(2*w+3)+3),by unfold AuxiliaryWeightBinary.price;omega,ticks_join h1 h2⟩

theorem encoded_shared_weight (h N m:ℕ) (hh:0<h) (hN:2≤N) (hm:0<m):
    let w:=width h N m
    ∃ t≤AuxiliaryWeightBinary.price w h,Ticks (Turing.TM2.step AuxiliaryWeightBinary.machine) t
      (AuxiliaryWeightBinary.input w h N m) (AuxiliaryWeightBinary.output w h N m):=by
  obtain ⟨hw,hn,hmb,_,hl,ha,hb⟩:=width_fit h N m hh
  exact encoded_weight_at_width _ h N m hw hN hn hl hm hmb ha hb

theorem width_bound (h N m:ℕ):width h N m≤(2*h+3)*(Nat.log 2 N+Nat.log 2 m+2)+2:=by
  unfold width SparseFallback.width AuxiliaryWeightMachine.width
  apply max_le
  · apply max_le
    · have h:=Nat.mul_le_mul_right (Nat.log 2 N+Nat.log 2 m+2) (show 1≤2*h+3 by omega);omega
    · have h1:=Nat.mul_le_mul_left (2*h) (show Nat.log 2 m+1≤Nat.log 2 N+Nat.log 2 m+2 by omega)
      have h2:=Nat.mul_le_mul_right (Nat.log 2 N+Nat.log 2 m+2) (show 2*h≤2*h+3 by omega)
      omega
  · have h1: max (Nat.log 2 N+1) (Nat.log 2 m+1)≤Nat.log 2 N+Nat.log 2 m+2:=max_le (by omega) (by omega)
    have h2:=Nat.mul_le_mul_left (h+2) h1
    have h3:=Nat.mul_le_mul_right (Nat.log 2 N+Nat.log 2 m+2) (show h+2≤2*h+3 by omega)
    omega
end SharpSparseBases.Algorithm.Binary.RawWidth
