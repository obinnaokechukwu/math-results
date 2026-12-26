module
public import SharpSparseBases.AlgorithmMachineGreedyRows
import Mathlib.Tactic

/-! Uniform explicit physical polynomial bound for the actual dense
row-cover/greedy mask scan. No input row-cover oracle or uncharged
lookup. Fixed dense table widths and unary indices dominate all costs. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace RowCoverSite
theorem readPrice_mono (i j w:ℕ) (h:i≤j):readPrice i w≤readPrice j w:=by
  unfold readPrice
  gcongr
end RowCoverSite
namespace RowCoverRow
theorem head_mono (x q X Q N:ℕ) (hx:x≤X) (hq:q≤Q):priceHead x q N≤priceHead X Q N:=by
  unfold priceHead
  have h₁:=RowCoverSite.readPrice_mono x X N hx
  have h₂:=RowCoverSite.readPrice_mono q Q N hq
  omega
theorem scanPrice_bound (x q N C X Q:ℕ) (hx:x≤X) (hq:q+C≤Q):
    scanPrice x q N C≤C*priceHead X Q N:=by
  induction C generalizing q with
  | zero=>simp [scanPrice]
  | succ C ih=>
    have h₁:=head_mono x q X Q N hx (by omega)
    have h₂:=ih (q+1) (by omega)
    rw [scanPrice,Nat.succ_mul]
    omega
end RowCoverRow
namespace GreedyRows
def headBound (X Q N C t:ℕ):ℕ:=C*RowCoverRow.priceHead X Q N+9*C+3*t+25
theorem headPrice_bound (x q N C t X Q:ℕ) (hx:x≤X) (hq:q+C≤Q):
    headPrice x q N C t≤headBound X Q N C t := by
  have h:=RowCoverRow.scanPrice_bound x q N C X Q hx hq
  unfold headPrice headBound
  omega
theorem scanPrice_bound (x q N C t R X Q:ℕ) (hx:x+R≤X) (hq:q+R*C≤Q):
    scanPrice x q N C t R≤R*headBound X Q N C t:=by
  induction R generalizing x q with
  | zero=>simp [scanPrice]
  | succ R ih=>
    rw [Nat.succ_mul] at hq
    have h₁:=headPrice_bound x q N C t X Q (by omega) (by omega)
    have h₂:=ih (x+1) (q+C) (by omega) (by omega)
    rw [scanPrice,Nat.succ_mul]
    omega
def polynomial (R C N t:ℕ):ℕ:=R*headBound R (R*C) N C t+R+4
theorem initial_price (R C N t:ℕ):
    scanPrice 0 0 N C t R+R+4≤polynomial R C N t:=by
  have h:=scanPrice_bound 0 0 N C t R R (R*C) (by simp) (by simp)
  unfold polynomial;omega
end GreedyRows
end SharpSparseBases.Algorithm.Binary
