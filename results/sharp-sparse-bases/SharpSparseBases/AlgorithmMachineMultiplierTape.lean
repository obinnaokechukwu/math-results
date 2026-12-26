module
public import SharpSparseBases.AlgorithmMachineMultiplierSource
public import SharpSparseBases.AlgorithmMachineScorePacket

/-! Standard one-tape execution of exact magnitude product. All
multiplier/denominator reads, schoolbook products and moves are
literal; physical input length and ordinary tape clock are explicit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierProduct
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→MultiplicationTM2.Phase ⊕ Fin 9
  | .mul p=>.inl p
  | .next=>.inr 0 | .marker=>.inr 1 | .bit=>.inr 2 | .reset=>.inr 3
  | .drop=>.inr 4 | .reverse=>.inr 5 | .finish=>.inr 6 | .done=>.inr 7 | .error=>.inr 8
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

theorem wire_length (w : ℕ) (ys : List ℕ) : (wire w ys).length=ys.length*(2*w+2)+1 := by
  induction ys with
  | nil=>simp [wire]
  | cons y ys ih=>
    simp only [wire,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
      ScorePacket.bitField_length,List.length_reverse,bits_length]
    simp only [wire,List.length_append,List.length_cons,List.length_nil] at ih
    rw [Nat.add_mul,one_mul]
    omega

def inputLength (w : ℕ) (ys : List ℕ) := w+ys.length*(2*w+2)+1
theorem input_bound (w x : ℕ) (ys : List ℕ) : Bounded (input w x ys).stk (inputLength w ys) := by
  intro k
  cases k with
  | inl k=>cases k <;> simp [input,cfg,owners,inputLength,bits_length]; omega
  | inr k=>cases k <;> simp [input,cfg,owners,inputLength,wire_length]

def clock (w n : ℕ) :=
  let T:=n*(20*w^2+21*w+9)+w+3
  T*(1+2*(2*(w+n*(2*w+2)+1+T*2)+3))

theorem encoded_one_tape (w x : ℕ) (ys : List ℕ) (hx:x<2^w)
    (hy : ∀ y∈ys,0<y ∧ y<2^w) (hprod:x*ys.prod<2^w) :
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock w ys.length,
      TrCfg (output w (x*ys.prod)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength w ys) (input w x ys)) z := by
  obtain ⟨n,hn,ht⟩:=encoded w x ys hx hy hprod
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound w x ys)) _ 2
    (input_bound w x ys) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  unfold clock inputLength
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.MultiplierProduct
