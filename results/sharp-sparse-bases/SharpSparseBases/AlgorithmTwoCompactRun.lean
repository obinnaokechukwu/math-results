module
public import SharpSparseBases.AlgorithmTwoRawSpecialize
public import SharpSparseBases.AlgorithmMachineCompactFactorClock

/-! Actual compact source factor producer for the first and paired h2
coefficient requests, with the same verified natural polynomial dimensions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def htwoCompactRequest (N l B d D : ℕ) (caps : Degree) (fs : List Factor) : Prop :=
  let w:=htwoCoefficientWidth N B
  let M:=4*(l+1)
  let L:=CompactFactor.inputBound (B+1) w d M D N
  ∃ z : TapeCfg CompactFactor.Alphabet CompactFactor.Phase CompactFactor.Reg,
    ∃ t≤CompactFactor.compactClock (B+1) w d M D N,
      TrCfg (CompactFactor.output (B+1) w (degrees caps) (CompactFactor.factorsWire (B+1) w fs.reverse)
        (AddressAction.actionsWire (B+1) w (AddressAction.factorActions caps fs))) z ∧
      Ticks (TM1.step (tr CompactFactor.machine)) t (packedTape L
        (CompactFactor.input (B+1) w (degrees caps) (CompactFactor.factorsWire (B+1) w fs.reverse) [] [false,false] none)) z

theorem firstTwoCompactRequest {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind)
    (hk : 0<k) :
    htwoCompactRequest N l B 2 ((l+1)*k) [l,k-1] (firstTwoFactors l f x) := by
  have ht:=CompactFactor.encoded_factors_one_tape (B+1) (htwoCoefficientWidth N B) (4*(l+1)) [l,k-1]
    (firstTwoFactors l f x)
    (fun g hg=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact (firstMultiplicityFactor_shape l (f j) (x j)).1.trans (by omega))
    (fun g hg m hm=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact ((firstMultiplicityFactor_shape l (f j) (x j)).2 m hm).1)
  simpa [htwoCompactRequest,firstTwoFactors,degrees_length,Nat.sub_add_cancel (by omega : 1≤k)] using ht

theorem pairTwoCompactRequest {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (hk : 0<k) :
    htwoCompactRequest N l B 3 ((l+1)*k*k) [l,k-1,k-1] (pairTwoFactors l f x y) := by
  have ht:=CompactFactor.encoded_factors_one_tape (B+1) (htwoCoefficientWidth N B) (4*(l+1)) [l,k-1,k-1]
    (pairTwoFactors l f x y)
    (fun g hg=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact (pairMultiplicityFactor_shape l (f j) (x j) (y j)).1)
    (fun g hg m hm=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact ((pairMultiplicityFactor_shape l (f j) (x j) (y j)).2 m hm).1)
  simpa [htwoCompactRequest,pairTwoFactors,degrees_length,Nat.sub_add_cancel (by omega : 1≤k),Nat.mul_assoc] using ht

end SharpSparseBases.Algorithm
