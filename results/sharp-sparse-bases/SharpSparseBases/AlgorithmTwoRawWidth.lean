module
public import SharpSparseBases.AlgorithmTwoFactorShape
public import SharpSparseBases.AlgorithmMachineAddressSourceClock
import Mathlib.Tactic

/-! # Polynomial expanded raw input sizes for every actual h=2 request.
These are bounds on the physical address-packet input ABI, not an assumption
that the compact-to-raw producer has already run. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary

def firstTwoFactors {N : ℕ} (l : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind) : List Factor :=
  List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j)

def pairTwoFactors {N : ℕ} (l : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind) : List Factor :=
  List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)

def htwoRawBound (N l _k B d D : ℕ) : ℕ :=
  N*(3*D+2)*AddressAction.rawActionMajorant (B+1) (htwoCoefficientWidth N B) d (4*(l+1))+2

theorem firstTwoRawBound {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    (AddressAction.actionsWire (B+1) (htwoCoefficientWidth N B)
      (AddressAction.factorActions [l,k-1] (firstTwoFactors l f x))).length≤
      htwoRawBound N l k B 2 ((l+1)*k) := by
  have hc : ∀ e∈([l,k-1] : Degree),e<2^(B+1) := by
    intro e he
    simp at he
    have h := Nat.lt_two_pow_self (n:=B+1)
    rcases he with rfl|rfl <;> omega
  have h := AddressAction.actual_DP_raw_queue_length (B+1) (htwoCoefficientWidth N B) (4*(l+1))
    [l,k-1] (firstTwoFactors l f x) hc
    (fun g hg m hm=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      obtain ⟨ha,he,_⟩:=(firstMultiplicityFactor_inputFits l (f j) B (hf j) (x j)).2 m hm
      exact ⟨ha,he⟩)
    (fun g hg=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact (firstMultiplicityFactor_shape l (f j) (x j)).1.trans (by omega))
  simpa [htwoRawBound,firstTwoFactors,degrees_length,Nat.sub_add_cancel (by omega : 1≤k)] using h

theorem pairTwoRawBound {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    (AddressAction.actionsWire (B+1) (htwoCoefficientWidth N B)
      (AddressAction.factorActions [l,k-1,k-1] (pairTwoFactors l f x y))).length≤
      htwoRawBound N l k B 3 ((l+1)*k*k) := by
  have hc : ∀ e∈([l,k-1,k-1] : Degree),e<2^(B+1) := by
    intro e he
    simp at he
    have h := Nat.lt_two_pow_self (n:=B+1)
    rcases he with rfl|rfl|rfl <;> omega
  have h := AddressAction.actual_DP_raw_queue_length (B+1) (htwoCoefficientWidth N B) (4*(l+1))
    [l,k-1,k-1] (pairTwoFactors l f x y) hc
    (fun g hg m hm=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      obtain ⟨ha,he,_⟩:=(pairMultiplicityFactor_inputFits l (f j) B (hf j) (x j) (y j)).2 m hm
      exact ⟨ha,he⟩)
    (fun g hg=>by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
      exact (pairMultiplicityFactor_shape l (f j) (x j) (y j)).1)
  simpa [htwoRawBound,pairTwoFactors,degrees_length,Nat.sub_add_cancel (by omega : 1≤k),Nat.mul_assoc] using h

end SharpSparseBases.Algorithm
