module
public import SharpSparseBases.AlgorithmMachineDescriptorOrder
public import SharpSparseBases.AlgorithmMachineWordNonzeroSource
import Mathlib.Tactic

/-! Exact finite weight-bank choice from actual computed common J
multiplier, initial signed Jnum magnitude, and literal penalty
condition. Zero magnitudes have the nonnegative sign, including
inactive penalty summands. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorWeight
inductive Family | hit | penalty | paired deriving DecidableEq,Repr,Fintype
inductive Owner | common | zero | jmag deriving DecidableEq,Repr,Fintype
def pick (m:Family) (flag:Bool):Owner:=match m with
  | .hit=>.common
  | .penalty=>if flag then .common else .zero
  | .paired=>.jmag
def sign (m:Family) (flag commonNZ jNonneg jNZ:Bool):Bool:=match m with
  | .hit=>true
  | .penalty=>!(flag&&commonNZ)
  | .paired=>!jNonneg||!jNZ
def weight (m:Family) (flag:Bool) (common:ℕ) (J:ℤ):ℤ:=match m with
  | .hit=>(common:ℤ)
  | .penalty=>if flag then -(common:ℤ) else 0
  | .paired=>-J
def mag (common:ℕ) (J:ℤ):Owner→ℕ
  | .common=>common | .zero=>0 | .jmag=>J.natAbs
theorem pick_exact (m:Family) (flag:Bool) (common:ℕ) (J:ℤ):
    mag common J (pick m flag)=(weight m flag common J).natAbs:=by
  cases m <;> cases flag <;> simp [pick,mag,weight]
theorem sign_exact (m:Family) (flag:Bool) (common:ℕ) (J:ℤ):
    sign m flag (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))=
      decide (0≤weight m flag common J):=by
  cases m with
  | hit=>simp [sign,weight]
  | penalty=>
    cases flag
    · rfl
    · by_cases h:0<common <;> simp [sign,weight,h] <;> omega
  | paired=>
    by_cases h:0≤J <;> by_cases hn:0<J.natAbs <;> simp [sign,weight,h,hn] <;> omega
theorem physical_word (w:ℕ) (m:Family) (flag:Bool) (common:ℕ) (J:ℤ):
    (bits w (mag common J (pick m flag))).reverse=(bits w (weight m flag common J).natAbs).reverse:=by rw [pick_exact]
theorem intRat_num (v:ℤ):((v:ℚ).num)=v:=by simp
end SharpSparseBases.Algorithm.Binary.DescriptorWeight
