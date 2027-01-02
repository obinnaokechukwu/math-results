module
public import Erdos1189.SupplyLossCoefficient
public import Erdos1189.SupplyMandatory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

theorem supply_primeListInterval_prime {a b:ℝ} {q:ℕ} (hq:q∈primeListInterval a b) :
    q.Prime:=Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1

theorem supply_optionalBand_prime {a:ℝ} {q:ℕ} (hq:q∈optionalBand a) : q.Prime :=
    supply_primeListInterval_prime hq

theorem supply_reservedPrime_prime (x:ℝ) (L:List ℝ) {q:ℕ}
    (hq:q∈reservedPrimeLabels x L) : q.Prime := by
  induction L with
  | nil =>
    change q∈(optionalBand (finalBandEndpoint x)).sort at hq
    exact supply_optionalBand_prime ((Finset.mem_sort _).mp hq)
  | cons d ds ih =>
    change q∈(optionalBand (x^d)).sort++reservedPrimeLabels x ds at hq
    rcases List.mem_append.mp hq with h|h
    · exact supply_optionalBand_prime ((Finset.mem_sort _).mp h)
    · exact ih h

theorem supply_actualReserve_prime {x a b:ℝ} {L:List ℝ} {q:ℕ}
    (hq:q∈actualBinReserve x a b L) : q.Prime := by
  unfold actualBinReserve at hq
  rcases mem_union.mp hq with h|h
  · rcases mem_union.mp h with h|h
    · exact supply_optionalBand_prime h
    · exact supply_optionalBand_prime h
  · exact supply_reservedPrime_prime x L (List.mem_toFinset.mp h)

theorem supply_actualDiscard_positive (P:PrimeBinParameters) (X:ℕ)
    (hR:∀ q∈P.reserve,q.Prime) : ∀ q∈supplyActualDiscard X P,0<q := by
  intro q hq
  unfold supplyActualDiscard at hq
  apply Nat.Prime.pos
  rcases mem_union.mp hq with h|h
  · rcases mem_union.mp h with h|h
    · exact hR q h
    · obtain ⟨a,_,ha⟩:=mem_biUnion.mp h
      exact (rawPrimeBin_prime_range P a (mem_sdiff.mp ha).1).1
  · exact supply_primeListInterval_prime h

/-- Actual endpoint products can contain at most h bins, because every
retained bin contains a prime above x^δ. -/
theorem supply_actual_type_length (X:ℕ) (P:PrimeBinParameters) (δ:ℝ) (hδ:0<δ)
    (hX:1<X) (hlo:P.lo=(X:ℝ)^δ) (hh:1≤δ*(P.h:ℝ)) :
    ∀ A:ConstructionType (retainedLargeEmbedding P) (fun a=>rawPrimeBinEnd P a.val) X,
      A.val.card≤P.h := by
  intro A
  have hX0:0<(X:ℝ):=by exact_mod_cast (show 0<X by omega)
  have hX1:1<(X:ℝ):=by exact_mod_cast hX
  have hl:0<Real.log (X:ℝ):=Real.log_pos hX1
  let u:RetainedPrimeBin P→ℕ:=fun a=>rawPrimeBinEnd P a.val
  have hEnd (a:RetainedPrimeBin P) : (X:ℝ)^δ≤(u a:ℝ) := by
    obtain ⟨q,hq⟩:=card_pos.mp (P.threshold_pos.trans_le a.property)
    have h1:=(rawPrimeBin_prime_range P a.val hq).2.2.1
    have h2:(q:ℝ)≤(u a:ℝ):=by exact_mod_cast (rawPrimeBin_end P a.val hq).1
    rw [←hlo]
    exact h1.le.trans h2
  have hUp:(∏ a∈A.val,(u a:ℝ))≤(X:ℝ):=by
    rw [←Nat.cast_prod]
    exact_mod_cast A.property.2
  have hLow:((X:ℝ)^δ)^A.val.card≤∏ a∈A.val,(u a:ℝ):=by
    rw [←prod_const]
    exact Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun a _=>hEnd a)
  have hP:0<((X:ℝ)^δ)^A.val.card:=by positivity
  have hLog:=Real.log_le_log hP (hLow.trans hUp)
  rw [←Real.rpow_mul_natCast hX0.le,Real.log_rpow hX0] at hLog
  have hcard:δ*(A.val.card:ℝ)≤1:=by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith
  have hcard':(A.val.card:ℝ)*δ≤(P.h:ℝ)*δ:=by linarith
  exact_mod_cast (mul_le_mul_iff_left₀ hδ).mp hcard'

end Erdos1189
