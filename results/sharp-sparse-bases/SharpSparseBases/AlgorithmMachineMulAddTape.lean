module
public import SharpSparseBases.AlgorithmMachineMulAdd

/-! # Standard ordinary tape lowering of actual multiply-and-accumulate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MulAdd
open Turing Turing.TM2to1
open CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase := ⟨.done⟩

def phaseCode : Phase→MultiplicationTM2.Phase ⊕ (Packet.Phase ⊕ (AdditionTM2.Phase ⊕ Unit))
  | .mul p=>.inl p | .pack p=>.inr (.inl p)
  | .add p=>.inr (.inr (.inl p)) | .done=>.inr (.inr (.inr ()))

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode]

instance : Finite Phase := Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem input_bound (w x y a : ℕ) : Bounded (input w x y a).stk w := by
  intro k
  cases k with
  | mul b=>exact MultiplicationTM2.encodedInput_bound w x y b
  | running=>simp [input,owners,bits_length]
  | _=>simp [input,owners]

def mulAddClock (w : ℕ) : ℕ :=
  let t:=20*w^2+26*w+11
  t*(1+3*(2*(w+t*3)+3))

theorem multiply_accumulate_one_tape (w x y a : ℕ) (hx : x<2^w) (hy : y<2^w)
    (h : x*y+a<2^w) :
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤mulAddClock w,∃ v s,
      TrCfg (⟨none,v,s⟩ : Cfg) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape w (input w x y a)) z ∧
      s .result=bits w (x*y+a) := by
  obtain ⟨n,hn,v,s,ht,hresult⟩:=multiply_accumulate w x y a hx hy h
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound w x y a)) _ 3 (input_bound w x y a) stack_calls
  refine ⟨z,t,ht'.trans ?_,v,s,hr,hs,hresult⟩
  unfold mulAddClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.MulAdd
