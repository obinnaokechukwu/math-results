module
public import SharpSparseBases.AlgorithmTwoRawRun
import Mathlib.Tactic

/-! # Actual h=2 first/paired raw-address request specialization. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def htwoRawRequest (N l B d D : ℕ) (caps : Degree) (fs : List Factor) : Prop :=
    let w:=htwoCoefficientWidth N B
    let prev:=baseTable caps
    let acts:=AddressAction.factorActions caps fs
    let L:=AddressAction.inputLength (B+1) w prev acts [false]
    L≤htwoAddressInputBound N l B d D ∧
    ∃ z : TapeCfg AddressAction.Alphabet AddressAction.Phase AddressAction.Reg,
      ∃ t≤htwoAddressClockBound N l B d D,
      TrCfg (AddressAction.output [] (AddressScan.records (AddressScan.degreeWords (B+1) prev))
        (FactorLoop.rawDPWire w caps fs)) z ∧
      Ticks (TM1.step (tr AddressAction.machine)) t (packedTape L
        (AddressAction.input (AddressAction.actionsWire (B+1) w acts)
          (AddressScan.records (AddressScan.degreeWords (B+1) prev)) [false] none)) z

theorem firstTwoRawRequest {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    htwoRawRequest N l B 2 ((l+1)*k) [l,k-1] (firstTwoFactors l f x) := by
  apply htwoAddress_request_run
  · simp [firstTwoFactors]
  · rfl
  · simp [degrees_length,Nat.sub_add_cancel (by omega : 1≤k)]
  · exact firstTwoRawBound l k B f x hf hk hkB hlB
  · intro e he
    simp at he
    have h := Nat.lt_two_pow_self (n:=B+1)
    rcases he with rfl|rfl <;> omega
  · intro g hg m hm
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
    obtain ⟨ha,he,_⟩:=(firstMultiplicityFactor_inputFits l (f j) B (hf j) (x j)).2 m hm
    exact ⟨ha,he⟩
  · intro g hg
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
    exact (firstMultiplicityFactor_shape l (f j) (x j)).1.trans (by omega)

theorem pairTwoRawRequest {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    htwoRawRequest N l B 3 ((l+1)*k*k) [l,k-1,k-1] (pairTwoFactors l f x y) := by
  apply htwoAddress_request_run
  · simp [pairTwoFactors]
  · rfl
  · simp [degrees_length,Nat.sub_add_cancel (by omega : 1≤k),Nat.mul_assoc]
  · exact pairTwoRawBound l k B f x y hf hk hkB hlB
  · intro e he
    simp at he
    have h := Nat.lt_two_pow_self (n:=B+1)
    rcases he with rfl|rfl <;> omega
  · intro g hg m hm
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
    obtain ⟨ha,he,_⟩:=(pairMultiplicityFactor_inputFits l (f j) B (hf j) (x j) (y j)).2 m hm
    exact ⟨ha,he⟩
  · intro g hg
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
    exact (pairMultiplicityFactor_shape l (f j) (x j) (y j)).1

end SharpSparseBases.Algorithm
