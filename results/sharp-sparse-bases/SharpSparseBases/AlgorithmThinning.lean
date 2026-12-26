module
public import SharpSparseBases.WeightedThinning
public import Mathlib.Data.List.FinRange
import all SharpSparseBases.WeightedThinning

/-! # The executable greedy choice of the maximal line packing

The noncomputable set-theoretic greedy selection in the finite geometry
proof is refined to the actual list enumeration supplied by the input.
Every test scans the fixed finite axes and pairs of retained input tuples. -/

@[expose] public section
namespace SharpSparseBases.Algorithm
universe u

def packingTest {h : ℕ} {T : Type u} [DecidableEq T]
    {P : Fin h → Type u} [∀ i, DecidableEq (P i)]
    (π : ∀ i, T → P i) (xs : List T) : Bool :=
  (List.finRange h).all fun i =>
    xs.all fun x => xs.all fun y => if π i x = π i y then decide (x = y) else true

theorem packingTest_correct {h : ℕ} {T : Type u} [DecidableEq T]
    {P : Fin h → Type u} [∀ i, DecidableEq (P i)]
    (π : ∀ i, T → P i) (xs : List T) :
    packingTest π xs = true ↔ LinePacking π xs.toFinset := by
  unfold packingTest LinePacking Set.InjOn
  simp only [List.all_eq_true,List.mem_finRange,Finset.mem_coe,List.mem_toFinset,true_implies]
  constructor
  · intro hh i x hx y hy he
    have ht := hh i x hx y hy
    simpa [he] using ht
  · intro hh i x hx y hy
    by_cases he : π i x = π i y
    · simp [hh i hx hy he]
    · simp [he]

def greedyPackList {h : ℕ} {T : Type u} [DecidableEq T]
    {P : Fin h → Type u} [∀ i,DecidableEq (P i)]
    (π : ∀ i,T → P i) : List T → List T → List T
  | [], kept => kept
  | x :: xs, kept =>
    greedyPackList π xs (if packingTest π (x::kept) then x::kept else kept)

theorem greedyPackList_refines {h : ℕ} {T : Type u} [DecidableEq T]
    {P : Fin h → Type u} [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)]
    (π : ∀ i,T → P i) (xs kept : List T) :
    (greedyPackList π xs kept).toFinset = greedyLinePack π xs kept.toFinset := by
  induction xs generalizing kept with
  | nil => rfl
  | cons x xs ih =>
    have htest : packingTest π (x::kept) = true ↔ LinePacking π (insert x kept.toFinset) := by
      simpa only [List.toFinset_cons] using packingTest_correct π (x::kept)
    by_cases h : packingTest π (x::kept) = true
    · rw [greedyPackList,ite_eq_left h,ih,greedyLinePack,ite_eq_left (htest.mp h)]
      rw [List.toFinset_cons]
    · have hn := mt htest.mpr h
      rw [greedyPackList,ite_eq_right h,ih,greedyLinePack,ite_eq_right hn]

end SharpSparseBases.Algorithm
