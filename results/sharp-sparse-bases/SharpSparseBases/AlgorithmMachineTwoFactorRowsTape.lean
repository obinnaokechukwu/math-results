module
public import SharpSparseBases.AlgorithmMachineTwoFactorRowsBounds
public import SharpSparseBases.AlgorithmMachineRawScoreTape

/-! Actual finite ordinary single-tape implementation of the complete h2
row/pair source factor preparation, from raw column kinds and prefix
multiplicities. Uses the same finite physical child machines as the
packed score core, with an exact polynomial in the source dimensions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
deriving instance Fintype for ColumnKind
deriving instance Fintype for TwoPlan
namespace Binary
set_option synthInstance.maxSize 1000
noncomputable section
namespace TwoPlanList
deriving instance Fintype for Kind
end TwoPlanList
namespace TwoMonomial
deriving instance Fintype for Phase
end TwoMonomial
namespace TwoPlanList
deriving instance Fintype for Phase
end TwoPlanList
namespace TwoPowers
deriving instance Fintype for Phase
end TwoPowers
namespace TwoLocalTerms
deriving instance Fintype for Phase
end TwoLocalTerms
namespace FactorialWeightTM2
deriving instance Fintype for Phase
end FactorialWeightTM2
namespace TwoFactorialTerms
deriving instance Fintype for Phase
end TwoFactorialTerms
namespace TwoFactorIteration
deriving instance Fintype for Phase
end TwoFactorIteration
namespace TwoFactorLoop
deriving instance Fintype for Phase
end TwoFactorLoop
namespace TwoFactorRows
deriving instance Fintype for Phase
end TwoFactorRows
namespace TwoFactorRows
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLength (w l : ℕ) (raw : List Bool):ℕ:=w+l+raw.length+1
set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
theorem input_bound (w l : ℕ) (raw : List Bool) : Bounded (start w l raw [false]).stk (inputLength w l raw) := by
  intro q
  cases q with
  | child q=>cases q with
    | inr q=>cases q <;> simp [start,cfg,owners,childState,inputLength]
    | inl q=>cases q with
      | block q=>cases q with
        | inl q=>simp [start,cfg,owners,childState,inputLength]
        | inr q=>cases q with
          | inl q=>cases q <;> simp [start,cfg,owners,childState,inputLength]
          | inr q=>cases q with
            | inr q=>simp [start,cfg,owners,childState,inputLength]
            | inl q=>cases q <;> simp [start,cfg,owners,childState,inputLength,bits_length] <;> omega
      | _=>simp [start,cfg,owners,childState,inputLength,bits_length] <;> omega
  | _=>simp [start,cfg,owners,inputLength] <;> omega
def tapeClock (w l N L : ℕ) : ℕ :=
  let T:=N*TwoFactorRowsBounds.onePoly w l+5
  T*(1+4*(2*(L+4*T)+3))
theorem first_one_tape (w l B : ℕ) {N : ℕ} (f : Fin N→ℕ) (k : Fin N→ColumnKind)
    (h : ∀ j,f j+l≤B) (hw : B*B+2*B<w) :
    let raw:=rowsWire w (TwoFactorRowsBounds.firstInputs f k)
    ∃ z : TapeCfg Alphabet Phase Reg, ∃ t ≤ tapeClock w l N (inputLength w l raw),
      TrCfg (output w l [] (CompactFactor.factorsWire w w
        (List.ofFn fun j=>firstMultiplicityFactor l (f j) (k j)).reverse)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength w l raw) (start w l raw [false])) z := by
  dsimp
  obtain ⟨t,ht,hT⟩:=TwoFactorRowsBounds.encoded_first_row w l B f k h hw
  let raw:=rowsWire w (TwoFactorRowsBounds.firstInputs f k)
  have hB:=input_bound w l raw
  obtain ⟨z,m,hm,hr,hT'⟩:=translate_run machine hT (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,m,hm.trans ?_,hr,hT'⟩
  unfold tapeClock
  change t*(1+4*(2*(inputLength w l raw+t*4)+3)) ≤ (N*TwoFactorRowsBounds.onePoly w l+5)*(1+4*(2*(inputLength w l raw+4*(N*TwoFactorRowsBounds.onePoly w l+5))+3))
  exact Nat.mul_le_mul ht (by omega)
theorem pair_one_tape (w l B : ℕ) {N : ℕ} (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (h : ∀ j,f j+l≤B) (hw : B*B+2*B<w) :
    let raw:=rowsWire w (TwoFactorRowsBounds.pairInputs f x y)
    ∃ z : TapeCfg Alphabet Phase Reg, ∃ t ≤ tapeClock w l N (inputLength w l raw),
      TrCfg (output w l [] (CompactFactor.factorsWire w w
        (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)).reverse)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength w l raw) (start w l raw [false])) z := by
  dsimp
  obtain ⟨t,ht,hT⟩:=TwoFactorRowsBounds.encoded_pair_row w l B f x y h hw
  let raw:=rowsWire w (TwoFactorRowsBounds.pairInputs f x y)
  have hB:=input_bound w l raw
  obtain ⟨z,m,hm,hr,hT'⟩:=translate_run machine hT (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,m,hm.trans ?_,hr,hT'⟩
  unfold tapeClock
  change t*(1+4*(2*(inputLength w l raw+t*4)+3)) ≤ (N*TwoFactorRowsBounds.onePoly w l+5)*(1+4*(2*(inputLength w l raw+4*(N*TwoFactorRowsBounds.onePoly w l+5))+3))
  exact Nat.mul_le_mul ht (by omega)

end TwoFactorRows
end
end Binary
end SharpSparseBases.Algorithm
