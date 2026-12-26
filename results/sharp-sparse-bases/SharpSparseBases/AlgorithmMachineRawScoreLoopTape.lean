module
public import SharpSparseBases.AlgorithmMachineRawScoreLoop

/-! Actual standard one-tape execution of the repeated raw score
controller with one retained denominator table and physical compact
source job stream. Each raw job generates all degree keys, addresses,
coefficient values and cleared multiplier internally. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→(Bool×FieldPacket.Phase) ⊕ ((Bool×RawScore.Phase) ⊕
    ((Bool×RawRetire.Phase) ⊕ (Bool ⊕ Fin 4)))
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

def inputLength (v : ℕ) (ds : List ℕ) (js : List Job) :=
  v+(MultiplierProduct.wire v ds).length+(js.flatMap Job.wire).length+1
theorem input_bound (v pos neg : ℕ) (ds : List ℕ) (js : List Job) :
    Bounded (input v pos neg ds js).stk (inputLength v ds js) := by
  intro k
  cases k with
  | inl k=>
    change (if k=denominatorBank then MultiplierProduct.wire v ds else []).length≤_
    split <;> simp [inputLength] ;omega
  | inr k=>
    cases k <;> rename_i k <;> cases k <;> simp [input,cfg,owners,inputLength,bits_length] <;> omega

def clock (v : ℕ) (ds : List ℕ) (js : List Job) :=
  let t:=price ds js
  t*(1+4*(2*(inputLength v ds js+t*4)+3))

theorem encoded_one_tape (v pos neg : ℕ) (ds : List ℕ) (js : List Job)
    (hj : ∀ j∈js,j.Valid ds ∧ j.accWidth=v)
    (hp : pos+sumPos ds js<2^v) (hn : neg+sumNeg ds js<2^v) :
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock v ds js,
      TrCfg (output v (pos+sumPos ds js) (neg+sumNeg ds js) ds) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength v ds js) (input v pos neg ds js)) z := by
  obtain ⟨n,hn',ht⟩:=encoded v pos neg ds js hj hp hn
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound v pos neg ds js)) _ 4
    (input_bound v pos neg ds js) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn' (by omega)

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
