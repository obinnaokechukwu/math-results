module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {h : ℕ} {T : Type u} [DecidableEq T] {P : Fin h→Type u}
  [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)]

def deleteCoordinate {α : Fin h→Type u} (i : Fin h) (x : ∀ j,α j) :
    ∀ j : {j : Fin h // j≠i}, α j.val := fun j=>x j.val

def LinePacking (π : ∀ i,T→P i) (M : Finset T) : Prop :=
  ∀ i,Set.InjOn (π i) (M : Set T)

def MaximalLinePacking (π : ∀ i,T→P i) (E M : Finset T) : Prop :=
  M⊆E ∧ LinePacking π M ∧ ∀ x∈E,LinePacking π (insert x M) → x∈M

def RequestMass (E : Finset T) (μ : T→ℝ) : Prop :=
  (∀ x,0≤μ x) ∧ ∑ x∈E,μ x=1

def collisionProbability (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ) (i : Fin h) : ℝ :=
  ∑ x∈E,∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y

theorem maximalLinePacking_thinning (π : ∀ i,T→P i) (E M : Finset T)
    (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h)
    (hM : MaximalLinePacking π E M) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ)
    (hcoll : ∀ i,collisionProbability π E μ i≤Δ/V) :
    V/((h:ℝ)^2*Δ)≤(M.card:ℝ) := by
  sorry

noncomputable def linePackingNumber (π : ∀ i,T→P i) (E : Finset T) : ℕ := by
  classical
  exact ((E.powerset.filter (LinePacking π)).image Finset.card).sup id

theorem linePackingNumber_spread_bound (π : ∀ i,T→P i) (E : Finset T)
    (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h) (V Δ : ℝ)
    (hV : 0<V) (hΔ : 1≤Δ) (hc : ∀ i,collisionProbability π E μ i≤Δ/V) :
    V/((h:ℝ)^2*Δ)≤(linePackingNumber π E:ℝ) := by
  sorry

omit [∀ i,Fintype (P i)] in
theorem linePackingNumber_uniform_spread (π : ∀ i,T→P i) (E : Finset T)
    (hE : E.Nonempty) (hh : 0<h) :
    ∃ μ : T→ℝ,RequestMass E μ ∧
      ∀ i,collisionProbability π E μ i=1/(linePackingNumber π E:ℝ) := by
  sorry

end SharpSparseBases

