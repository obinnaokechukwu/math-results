module
public import TwoTapes.Schedule

@[expose] public section
namespace TwoTapes.TrailingInput

/-- The first complete dyadic run long enough to provide the pre-report
following T commands. Its physical-space scale is at most 2(T+1). -/
theorem texEpochActualNextReportDyadicHorizon (T : Nat) :
    let s := (T+1).log2
    T+1≤TwoTapes.Schedule.epochTotal (1+s) ∧
      2^s≤T+1 ∧ 2^(1+s)≤2*(T+1) := by
  intro s
  have lo : 2^s≤T+1 := Nat.log2_self_le (by omega : T+1≠0)
  have hi : T+1<2^(s+1) := Nat.lt_log2_self
  have h := TwoTapes.Schedule.epochTotal_eq (1+s)
  have powEq : 2^(1+s)=2^s*2 := by rw [Nat.add_comm 1 s,Nat.pow_succ]
  have order : 1+s=s+1 := by omega
  have hi' : T+1<2^(1+s) := by rw [order]; exact hi
  refine ⟨by omega,lo,?_⟩
  rw [powEq]
  omega

end TwoTapes.TrailingInput
