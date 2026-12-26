module
public import SharpSparseBases.AlgorithmMachineSignedMagnitude
public import SharpSparseBases.AlgorithmMachineProductTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SignedMagnitude
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.left false false⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
theorem input_bound (w p n : ℕ) : Bounded (input w p n).stk w := by
  intro k;cases k <;> simp [input,cfg,owners,bits_length]
def tapeClock (w : ℕ) : ℕ:= (5*w+5)*(1+3*(2*(w+3*(5*w+5))+3))
theorem encoded_one_tape (w p n : ℕ) (hp : p<2^w) (hn : n<2^w) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤tapeClock w,
      TrCfg (output w p n) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape w (input w p n)) z := by
  have h:=encoded_magnitude w p n hp hn
  have hB:=input_bound w p n
  obtain ⟨z,t,ht,hr,hT⟩:=translate_run machine h (packedTape_related _ _ hB) _ 3 hB stack_calls
  exact ⟨z,t,by simpa [tapeClock,Nat.mul_comm] using ht,hr,hT⟩
end SharpSparseBases.Algorithm.Binary.SignedMagnitude
