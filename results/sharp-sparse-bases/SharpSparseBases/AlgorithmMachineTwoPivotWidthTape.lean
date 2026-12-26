module
public import SharpSparseBases.AlgorithmMachineTwoPivotWidthSource

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPivotWidthSource
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
noncomputable section
def inputMax (P:ℕ):ℕ:=P
def clockMax (P:ℕ):ℕ:=27+UnaryHornerCircuit.clock 3 (P+21)+1
theorem value_bound (N r P:ℕ) (hN:N≤P) (hr:r≤P):
    ∀ j:Fin 8,seedVals N r 27 j≤P+21:=by
  intro j;fin_cases j <;> simp [seedVals] <;> omega
theorem price_bound (N r P:ℕ) (hN:N≤P) (hr:r≤P):
    27+UnaryHornerCircuit.priceFrom gates 0 (seedVals N r 27)+1≤clockMax P:=by
  have h:=UnaryHornerCircuit.price_bound gates 0 (seedVals N r 27) (P+21) (value_bound N r P hN hr)
  unfold clockMax
  simp only [Nat.sub_zero] at h
  omega
theorem input_bound (N r P:ℕ) (hN:N≤P) (hr:r≤P):Bounded (input N r).stk (inputMax P):=by
  intro j;cases j with
  | source i=>fin_cases i <;> simp [input,cfg,UnaryHornerCircuit.cfg,FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,seedVals,inputMax] <;> omega
  | _=>simp [input,cfg,UnaryHornerCircuit.cfg,FiniteFanout.owners,inputMax]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def ordinaryBound (P:ℕ):ℕ:=clockMax P*(1+5*(2*(inputMax P+5*clockMax P)+3))
theorem actual_one_tape (N r P:ℕ) (hN:N≤P) (hr:r≤P):
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryBound P,TrCfg (output N r) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputMax P) (input N r)) z:=by
  have h:=actual N r
  have hmax:=price_bound N r P hN hr
  have hb:=input_bound N r P hN hr
  obtain ⟨z,m,hm,hz,ht⟩:=translate_run machine h (packedTape_related _ _ hb) _ 5 hb calls
  refine ⟨z,m,hm.trans ?_,hz,ht⟩
  unfold ordinaryBound
  exact Nat.mul_le_mul hmax (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoPivotWidthSource
