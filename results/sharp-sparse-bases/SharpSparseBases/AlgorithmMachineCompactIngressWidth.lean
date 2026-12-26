module
public import SharpSparseBases.AlgorithmMachineRawArithmeticBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngress
open SharpSparseBases.Algorithm
theorem weightedWidth_eq {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    RawArithmeticBudget.weightedWidth N sizes qs fr=
      RawArithmeticBudget.P_common (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr):=by
  let h:=d+2
  let S:=AxisCompactWidth.augmentedSize N qs.length sizes qs fr
  have hs:RawPadding.compactSize N qs.length sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hl:=RawPadding.compact_logs N qs.length sizes qs
  have hX:(S+1)^2≤RawArithmeticBudget.X h S:=by
    unfold RawArithmeticBudget.X h
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hS:2*S+1≤RawArithmeticBudget.X h S:=by nlinarith
  have hb:= (RawArithmeticBudget.components h S).2.2.2.2
  have hM:(2*h+3)*S+2≤RawArithmeticBudget.P_common h S:=by
    unfold RawArithmeticBudget.P_common
    have hm:=Nat.mul_le_mul_left h hS
    have hq:2*h*S+h≤h*RawArithmeticBudget.X h S:=by nlinarith
    nlinarith
  have hW:RawWidth.width h N qs.length≤RawArithmeticBudget.P_common h S:=
    (RawPadding.shared_width_compact N qs.length sizes qs).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _).trans hM)
  have hR:Nat.log 2 (h*N)+1≤RawArithmeticBudget.P_common h S:=by
    have hr:=RawPadding.rank_log_bound h N
    have hh:h+S≤(2*h+3)*S+2:=by
      have hp:1≤S:=by omega
      nlinarith
    omega
  unfold RawArithmeticBudget.weightedWidth RawPadding.chooseWidth
  change max (RawWidth.width h N qs.length) (max (Nat.log 2 (h*N)+1) (RawArithmeticBudget.P_common h S))=_
  rw [max_eq_right hR,max_eq_right hW]
end SharpSparseBases.Algorithm.Binary.CompactIngress
