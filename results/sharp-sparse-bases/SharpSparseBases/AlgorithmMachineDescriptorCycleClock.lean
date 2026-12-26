module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleExact
public import SharpSparseBases.AlgorithmMachineDescriptorFactorClock
import Mathlib.Tactic

/-! Uniform explicit polynomial for an actual physical descriptor
tuple cycle given a bound on actual input/record dimensions. The
source whole-loop counts and physical initialization remain separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing CountedStackCompiler
theorem fanout_bound {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool) (P:ℕ)
    (h:∀ j,(src j).length≤P):
    LocalRouteCopy.priceFrom route i src≤(D-i.val)*(2*P+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  have h₀:=h (route i)
  split
  · rename_i hi
    have hh:=fanout_bound route ⟨i.val+1,hi⟩ src P h
    change LocalRouteCopy.priceFrom route ⟨i.val+1,hi⟩ src≤(D-(i.val+1))*(2*P+4)+1 at hh
    rw [show D-i.val=D-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
    omega
  · rw [show D-i.val=1 by have:=i.isLt;omega,Nat.one_mul]
    omega
termination_by D-i.val
decreasing_by omega

theorem writer_bound (fields:Fin 12→List Bool) (n P:ℕ) (h:∀ i,(fields i).length≤P):
    FieldPacketWriter.size fields n≤n*(P+2):=by
  induction n with
  | zero=>simp [FieldPacketWriter.size]
  | succ n ih=>
    rw [FieldPacketWriter.size_succ,Nat.succ_mul]
    have hh:=h (FieldPacketWriter.atIdx n)
    omega
theorem factor_clock_mono {L b w P:ℕ} (hL:L≤P) (hb:b≤P) (hw:w≤P):
    DescriptorFactor.bound L b w≤DescriptorFactor.bound P P P:=by
  unfold DescriptorFactor.bound RawTokenStream.majorant DescriptorFactor.descBound MarkedRowRead.price MarkedRowRead.densePrice
    DescriptorFactor.wireBound WeightedFactors.perToken WeightedTag.tagPrice TinyMono.monoPrice CompactBounds.monomialLen CompactBounds.degreeLen
  simp only [List.length_replicate]
  gcongr

def jobClock (P:ℕ):ℕ:=DescriptorFactor.bound P P P+12*(P+2)+3
def emitClock (P:ℕ):ℕ:=DescriptorContext.K*(2*P+4)+1+DescriptorRetire.price (jobClock P) P+2
def cycleClock (K P:ℕ):ℕ:=K*(P+2)+2+emitClock P+K*(P+emitClock P*6+P+1)+3

theorem cycle_price_bound {K R C N:ℕ} (P:ℕ) (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j a d:ℕ)
    (ranks:List ℕ) (l b w:ℕ) (fields:Fin 12→List Bool) (src:Fin 20→List Bool)
    (hp:∀ z∈ranks,z<N) (hL:DescriptorFactor.inputLen I marks i j a d ranks l b w≤P)
    (hb:b≤P) (hw:w≤P) (hf:∀ i,(fields i).length≤P) (hs:∀ i,(src i).length≤P):
    let T:=DescriptorFactor.price m I marks x y c i j a d ranks l b w+FieldPacketWriter.size fields 12+3
    let price:=LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+DescriptorRetire.price T P+2
    K*(P+2)+2+price+K*(P+price*6+P+1)+3≤cycleClock K P:=by
  intro T price
  have hfactor:DescriptorFactor.price m I marks x y c i j a d ranks l b w≤DescriptorFactor.bound P P P:=
    (DescriptorFactor.price_bound m I marks x y c i j a d ranks l b w hp).trans (factor_clock_mono hL hb hw)
  have hwriter:=writer_bound fields 12 P hf
  have hT:T≤jobClock P:=by unfold T jobClock;omega
  have hfan:=fanout_bound DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src P hs
  change LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src≤(DescriptorContext.K-0)*(2*P+4)+1 at hfan
  simp only [Nat.sub_zero] at hfan
  have hret:DescriptorRetire.price T P≤DescriptorRetire.price (jobClock P) P:=by unfold DescriptorRetire.price;gcongr
  have hpr:price≤emitClock P:=by unfold price emitClock;omega
  unfold cycleClock
  gcongr
end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
