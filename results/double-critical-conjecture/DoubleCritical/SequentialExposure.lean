module

public import DoubleCritical.IndependentExposure
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Sequential exposure for the ordered 200-vertex recognition estimate
(11). Here a prefix is a literal tuple of all already sampled block
bijections, and a local tested set may depend on that entire prefix.
The bound multiplies only after proving each conditional finite count for
every retained prefix. This does not assume independence of the matched
events across the 200 vertices. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Set of permissible one-coordinate extensions of a finite history. -/
def extendHistories {A B : Type*} [DecidableEq A] [DecidableEq B]
    (histories : Finset A) (next : A→Finset B) : Finset (A×B) :=
  histories.biUnion (fun a => (next a).image (fun b => (a,b)))

/-- Bound the exact number of permissible histories with an extra
coordinate. The estimate applies to an arbitrary history-dependent
constraint, even where different histories permit different next sets. -/
theorem extend_history_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    [Fintype B] (histories : Finset A) (next : A→Finset B) (d u : ℕ)
    (h : ∀ a∈histories,(next a).card*d≤Fintype.card B*u) :
    (extendHistories histories next).card*d ≤ histories.card*Fintype.card B*u := by
  calc
    _ ≤ (∑ a∈histories, ((next a).image (fun b => (a,b))).card)*d :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ (∑ a∈histories,(next a).card)*d := Nat.mul_le_mul_right _
      (Finset.sum_le_sum fun a _ => Finset.card_image_le)
    _ = ∑ a∈histories,(next a).card*d := Finset.sum_mul _ _ _
    _ ≤ ∑ _a∈histories,Fintype.card B*u := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_assoc]

universe vHist

/-- Nested tuples, exposing one independent full block sample at a time. -/
def History (Ω : ℕ→Type vHist) : ℕ→Type vHist
  | 0 => PUnit.{vHist+1}
  | n+1 => History Ω n × Ω n

instance historyFintype (Ω : ℕ→Type vHist) [∀ n,Fintype (Ω n)] (n : ℕ) :
    Fintype (History Ω n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit.{vHist+1})
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (History Ω n × Ω n))

def keptHistories (Ω : ℕ→Type vHist) [∀ n,Fintype (Ω n)]
    (test : ∀ n,History Ω n→Finset (Ω n)) : ∀ n,Finset (History Ω n)
  | 0 => {PUnit.unit}
  | n+1 => extendHistories (keptHistories Ω test n) (test n)

/-- Exact sequential estimate with a different bound at every step. No
actual conditional probability bounds are hidden in the definition of
keptHistories: they are proved using atLeast_ratio on the actual
fresh phase-permutation product for each earlier-vertex history. -/
theorem sequential_exposure {Ω : ℕ→Type vHist} [∀ n,Fintype (Ω n)]
    (test : ∀ n,History Ω n→Finset (Ω n)) (d u : ℕ→ℕ)
    (h : ∀ n a,a∈keptHistories Ω test n →
      (test n a).card*d n≤Fintype.card (Ω n)*u n) (n : ℕ) :
    (keptHistories Ω test n).card*(∏ k∈Finset.range n,d k) ≤
      Fintype.card (History Ω n)*(∏ k∈Finset.range n,u k) := by
  induction n with
  | zero =>
    have hc : Fintype.card (History Ω 0) = 1 :=
      @Fintype.card_unique PUnit.{vHist+1} inferInstance (historyFintype Ω 0)
    simp [keptHistories,hc]
    exact (Finset.card_singleton (PUnit.unit : History Ω 0)).le
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    have hb := extend_history_count (keptHistories Ω test n) (test n) (d n) (u n) (h n)
    have hc : Fintype.card (History Ω (n+1)) =
        Fintype.card (History Ω n)*Fintype.card (Ω n) := by
      change Fintype.card (History Ω n × Ω n)=_
      simp
    rw [hc]
    calc
      _ = ((extendHistories (keptHistories Ω test n) (test n)).card*d n)*
          (∏ k∈Finset.range n,d k) := by
        rw [keptHistories]
        ac_rfl
      _ ≤ (keptHistories Ω test n).card*Fintype.card (Ω n)*u n*
          (∏ k∈Finset.range n,d k) := Nat.mul_le_mul_right _ hb
      _ = ((keptHistories Ω test n).card*(∏ k∈Finset.range n,d k))*
            (Fintype.card (Ω n)*u n) := by ac_rfl
      _ ≤ (Fintype.card (History Ω n)*(∏ k∈Finset.range n,u k))*
            (Fintype.card (Ω n)*u n) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- Each of the i preceding vertices must share a bin with the new
vertex. A bin of the latter can cover at most 31 predecessors, so at
least ceil(i/31) distinct phases are needed. The inequality is counting,
not an additional event assumption. -/
theorem matched_phase_lower_bound {I V : Type*} [DecidableEq V] [DecidableEq I]
    (predecessors : Finset V) (phases : Finset I) (hitSets : I→Finset V)
    (hall : predecessors⊆phases.biUnion hitSets)
    (hcap : ∀ t∈phases,(hitSets t).card≤31) :
    predecessors.card≤31*phases.card := by
  calc
    _ ≤ (phases.biUnion hitSets).card := Finset.card_le_card hall
    _ ≤ ∑ t∈phases,(hitSets t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t∈phases,31 := Finset.sum_le_sum hcap
    _ = _ := by simp [Nat.mul_comm]

/-- Exact arithmetic for the 200 ordered exposures; using ceiling (and
even the weaker i/31 sum) supplies the exponent 640 conservatively. -/
def requiredPhaseCount (i : ℕ) : ℕ := (i+30)/31

theorem recognition_required_sum :
    640≤∑ i∈Finset.range 200,requiredPhaseCount i := by
  have h20 : (∑ i∈Finset.range 20,requiredPhaseCount i)=19 := by decide
  have h40 : (∑ i∈Finset.range 40,requiredPhaseCount i)=47 := by
    calc
      _ = (∑ i∈Finset.range 20,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (20+i)) :=
        Finset.sum_range_add requiredPhaseCount 20 20
      _ = 47 := by rw [h20]; decide
  have h60 : (∑ i∈Finset.range 60,requiredPhaseCount i)=87 := by
    calc
      _ = (∑ i∈Finset.range 40,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (40+i)) :=
        Finset.sum_range_add requiredPhaseCount 40 20
      _ = 87 := by rw [h40]; decide
  have h80 : (∑ i∈Finset.range 80,requiredPhaseCount i)=144 := by
    calc
      _ = (∑ i∈Finset.range 60,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (60+i)) :=
        Finset.sum_range_add requiredPhaseCount 60 20
      _ = 144 := by rw [h60]; decide
  have h100 : (∑ i∈Finset.range 100,requiredPhaseCount i)=210 := by
    calc
      _ = (∑ i∈Finset.range 80,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (80+i)) :=
        Finset.sum_range_add requiredPhaseCount 80 20
      _ = 210 := by rw [h80]; decide
  have h120 : (∑ i∈Finset.range 120,requiredPhaseCount i)=290 := by
    calc
      _ = (∑ i∈Finset.range 100,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (100+i)) :=
        Finset.sum_range_add requiredPhaseCount 100 20
      _ = 290 := by rw [h100]; decide
  have h140 : (∑ i∈Finset.range 140,requiredPhaseCount i)=385 := by
    calc
      _ = (∑ i∈Finset.range 120,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (120+i)) :=
        Finset.sum_range_add requiredPhaseCount 120 20
      _ = 385 := by rw [h120]; decide
  have h160 : (∑ i∈Finset.range 160,requiredPhaseCount i)=489 := by
    calc
      _ = (∑ i∈Finset.range 140,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (140+i)) :=
        Finset.sum_range_add requiredPhaseCount 140 20
      _ = 489 := by rw [h140]; decide
  have h180 : (∑ i∈Finset.range 180,requiredPhaseCount i)=609 := by
    calc
      _ = (∑ i∈Finset.range 160,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (160+i)) :=
        Finset.sum_range_add requiredPhaseCount 160 20
      _ = 609 := by rw [h160]; decide
  have h200 : (∑ i∈Finset.range 200,requiredPhaseCount i)=742 := by
    calc
      _ = (∑ i∈Finset.range 180,requiredPhaseCount i) +
          (∑ i∈Finset.range 20,requiredPhaseCount (180+i)) :=
        Finset.sum_range_add requiredPhaseCount 180 20
      _ = 742 := by rw [h180]; decide
  rw [h200]
  decide

end

end DoubleCritical.FiniteExposure
