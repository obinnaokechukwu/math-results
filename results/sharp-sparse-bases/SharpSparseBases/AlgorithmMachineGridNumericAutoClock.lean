module
public import SharpSparseBases.AlgorithmMachineGridNumericSourceBounds
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
/-- In a real nonempty incidence class the multiplicity obeys 2^v≤r. Consequently
none of the unary setup or numeric B/RT clocks are exponential in raw size. -/
theorem auto_clock_compact (d D q:ℕ):∃ C j:ℕ,∀ S w globalN R r A v,
    w≤D*(S+1)^q → globalN≤D*(S+1)^q → R≤D*(S+1)^q → r≤D*(S+1)^q → A≤D*(S+1)^q →
    v≤r → 2^v≤r →
    let U:=scalarU r A v
    tapeClock d (w+R+U) (budgetP d (uniformV d U U globalN R) w)≤C*(S+1)^j:=by
  obtain ⟨C,j,h⟩:=source_clock_compact d (4*D+33) q
  refine ⟨C,j,?_⟩
  intro S w globalN R r A v hw hN hR hr hA hv hg U
  have h1:1≤(S+1)^q:=Nat.one_le_pow _ _ (by omega)
  have hU:U≤(4*D+33)*(S+1)^q:=by
    have hu:=scalarU_bound r A v (D*(S+1)^q) hr hA hv hg
    change scalarU r A v≤_
    rw [Nat.add_mul,Nat.mul_assoc]
    have h33:33≤33*(S+1)^q:=by omega
    omega
  have hq:D*(S+1)^q≤(4*D+33)*(S+1)^q:=Nat.mul_le_mul_right _ (by omega)
  exact h S U U globalN R w hU hU (hN.trans hq) (hR.trans hq) (hw.trans hq)
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
