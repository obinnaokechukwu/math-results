module
public import SharpSparseBases.AlgorithmMachineCountCoefficient

/-! # Ordinary one-tape coefficient-number execution.
The finite physical stack controller includes base initialization,
every DP update, and exact final table lookup. The actual unary and raw
degree wire input size is included in the ordinary-machine clock. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

namespace BaseFactor
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→BaseRow.Phase ⊕ (FactorLoop.Phase ⊕ Bool)
  | .base p=>.inl p | .factor p=>.inr (.inl p)
  | .reset=>.inr (.inr false) | .done=>.inr (.inr true)
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end BaseFactor

namespace CountCoefficient
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→BaseFactor.Phase ⊕ (RowLookup.Phase ⊕ Bool)
  | .dp p=>.inl p | .read p=>.inr (.inl p)
  | .reset=>.inr (.inr false) | .done=>.inr (.inr true)
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [phaseCode]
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

def inputLength (D w off : ℕ) (wire : List Bool) := D+w+off+wire.length

theorem input_bound (D w off : ℕ) (wire : List Bool) :
    Bounded (input D w off wire).stk (inputLength D w off wire) := by
  intro k
  cases k with
  | inr b=>cases b <;> simp [input,owners,RowLookup.owners,RowLookup.tokens,inputLength] <;> omega
  | inl b=>
    cases b with
    | inr b=>cases b <;> simp [input,owners,BaseFactor.input,BaseFactor.owners,inputLength] ; omega
    | inl b=>
      cases b with
      | core b=>
        cases b with
        | stream=>simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,CoeffLoop.owners,inputLength]
        | core b=>
          cases b with
          | mulAdd j=>
            cases j with
            | mul k=>cases k <;> simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,
                CoeffLoop.owners,CoeffLoad.coreOwners,inputLength]
            | _=>simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,
                CoeffLoop.owners,CoeffLoad.coreOwners,inputLength]
          | _=>simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,
                CoeffLoop.owners,CoeffLoad.coreOwners,inputLength]
      | zero=>simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,RowLoop.zeroWord,inputLength];omega
      | _=>simp [input,owners,BaseFactor.input,BaseFactor.owners,RowBridge.owners,inputLength]

def stackClock (w D M n off : ℕ) :=
  D*(2*w+3)+FactorLoop.factorMajorant w D M n+2*off+3*w+12
def clock (w D M n off L : ℕ) :=
  let t:=stackClock w D M n off
  t*(1+4*(2*(L+t*4)+3))

theorem encoded_one_tape (caps : Degree) (fs : List Factor) (T W M : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M)
    (q : Degree) (s : CoeffLoop.Split) (hq : CoeffLoop.splitTable q (coefficientDP caps fs)=some s) :
    let w:=FactorLoop.commonWidth fs T W
    let D:=(degrees caps).length
    let off:=s.pre.length*w
    let wire:=FactorLoop.rawDPWire w caps fs
    let L:=inputLength D w off wire
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock w D M fs.length off L,
      TrCfg (output w (encodeRow w (coefficientDP caps fs)) (bits w (lookup (coefficientDP caps fs) q))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input D w off wire)) z := by
  intro w D off wire L
  obtain ⟨n,hn,ht⟩:=encoded caps fs T W M hT hW hM q s hq
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound D w off wire)) _ 4
    (input_bound D w off wire) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  change n≤stackClock w D M fs.length off at hn
  unfold clock
  exact Nat.mul_le_mul hn (by omega)
end CountCoefficient
end SharpSparseBases.Algorithm.Binary
