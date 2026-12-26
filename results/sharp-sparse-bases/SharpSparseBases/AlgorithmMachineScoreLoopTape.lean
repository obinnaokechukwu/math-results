module
public import SharpSparseBases.AlgorithmMachineScoreLoop
public import SharpSparseBases.AlgorithmMachineMulAddTape
public import SharpSparseBases.AlgorithmMachineAddressActionClock

/-! # Standard one-tape semantics for the actual full signed-score loop
Exact finite phase dictionary, raw encoded input owner bound, and literal
ordinary TM1 execution. The clock is based on the sum of the actual
per-job source address and numeric machine majorants, including actual
physical parsing and retirement. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 1000
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

namespace ScoreTerm
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→CountCoefficient.Phase ⊕ (PadWord.Phase ⊕ (MulAdd.Phase ⊕ Unit))
  | .coeff p=>.inl p | .pad p=>.inr (.inl p) | .mul p=>.inr (.inr (.inl p))
  | .done=>.inr (.inr (.inr ()))
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end ScoreTerm

namespace AddressScore
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→AddressAction.Phase ⊕ (ScoreTerm.Phase ⊕ Bool)
  | .address p=>.inl p | .score p=>.inr (.inl p)
  | .reset=>.inr (.inr false) | .done=>.inr (.inr true)
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end AddressScore

namespace ScoreLoop
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→(Bool×ScorePacket.Phase) ⊕ ((Bool×AddressScore.Phase) ⊕
    ((Bool×ScoreRetire.Phase) ⊕ (Bool ⊕ Fin 4)))
  | .load s p=>.inl (s,p)
  | .score s p=>.inr (.inl (s,p))
  | .retire s p=>.inr (.inr (.inl (s,p)))
  | .reset s=>.inr (.inr (.inr (.inl s)))
  | .next=>.inr (.inr (.inr (.inr 0)))
  | .sign=>.inr (.inr (.inr (.inr 1)))
  | .done=>.inr (.inr (.inr (.inr 2)))
  | .error=>.inr (.inr (.inr (.inr 3)))
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputLength (v : ℕ) (js : List Job) := v+(js.flatMap Job.wire).length+1
theorem input_bound (v pos neg : ℕ) (js : List Job) :
    Bounded (input v pos neg js).stk (inputLength v js) := by
  intro k
  cases k with
  | inl k=>simp [input,cfg,owners,inputLength]
  | inr k=>
    cases k <;> rename_i k <;> cases k <;> simp [input,cfg,owners,inputLength,bits_length] <;> omega

def clock (v : ℕ) (js : List Job) :=
  let t:=price js
  t*(1+4*(2*(inputLength v js+t*4)+3))

theorem encoded_one_tape (v pos neg : ℕ) (js : List Job)
    (hj : ∀ j∈js,j.Valid ∧ j.accWidth=v)
    (hp : pos+sumPos js<2^v) (hn : neg+sumNeg js<2^v) :
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock v js,
      TrCfg (output v (pos+sumPos js) (neg+sumNeg js)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength v js) (input v pos neg js)) z := by
  obtain ⟨n,hn',ht⟩:=encoded v pos neg js hj hp hn
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound v pos neg js)) _ 4
    (input_bound v pos neg js) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn' (by omega)

end ScoreLoop
end SharpSparseBases.Algorithm.Binary
