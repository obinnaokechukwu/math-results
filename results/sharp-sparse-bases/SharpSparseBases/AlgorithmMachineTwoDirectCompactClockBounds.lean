module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawClockBounds
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawClockBounds
open SampleGroupAttempt
/-- Any physically justified linear size bound on the explicit dimensions
transfers the fixed unary clock to the original compact input size. -/
theorem linear_compact_poly {f:ℕ→ℕ} (h:Poly1 f) (a:ℕ):
    ∃M k:ℕ,∀ S X,X≤a*(S+1)→f X≤M*(S+1)^k:=by
  obtain ⟨M,k,hM⟩:=h
  refine ⟨M*(a+1)^k,k,fun S X hX=>?_⟩
  have h1:X+1≤(a+1)*(S+1):=by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc
    f X≤M*(X+1)^k:=hM X
    _≤M*((a+1)*(S+1))^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _=M*(a+1)^k*(S+1)^k:=by rw [mul_pow,Nat.mul_assoc]
theorem compact_clock_poly (a:ℕ):
    ∃M k:ℕ,∀ S X,X≤a*(S+1)→clockP X≤M*(S+1)^k:=linear_compact_poly clock_poly a
theorem compact_input_poly (a:ℕ):
    ∃M k:ℕ,∀ S X,X≤a*(S+1)→inputP X≤M*(S+1)^k:=linear_compact_poly input_poly a
theorem compact_ordinary_poly (a:ℕ):
    ∃M k:ℕ,∀ S X,X≤a*(S+1)→ ordinaryClock X≤M*(S+1)^k:=linear_compact_poly ordinary_poly a
end SharpSparseBases.Algorithm.Binary.TwoDirectRawClockBounds
