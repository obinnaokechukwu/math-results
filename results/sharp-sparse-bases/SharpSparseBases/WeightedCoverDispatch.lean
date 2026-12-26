module
public import SharpSparseBases.WeightedCoverAssembly
public import SharpSparseBases.WeightedSourceGrid
import Mathlib.Tactic

/-! # Actual finite source step: exceptional and ordinary row dispatch -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
universe u
variable {d : ℕ} (P : Parameters d)
variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

noncomputable def exceptionalNeighbors (ε : ℝ) (n : ℕ)
    {F : Finset (GridCell X Y Z)} {g : GridDraw Z (fun i=>P.b i.castSucc n)}
    (G : RetainedGrid F g) (S : Finset X) (x : X) : Finset X :=
  by classical exact S.filter (fun x'=>x≠x' ∧ P.pivotThreshold ε n<
    ((GridRowColumns G x∩GridRowColumns G x').card:ℝ))

/-- The actual intermediate grid and exact exception test. In the
ordinary case, the callback is given the genuine retained row sets
with proved left-column counts and the exact neighbor restriction. -/
theorem actual_grid_step_dispatch (Q : ℕ→ℝ) (n : ℕ) (ε η budget : ℝ)
    (he : P.GridEnvelope Q n) (hp : P.PivotEnvelope ε η n)
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (hR : 0<Fintype.card X) (hRN : (Fintype.card X:ℝ)≤P.N n)
    (hr : (Fintype.card C:ℝ)=P.r n) (hr0 : 0<Fintype.card C)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤F.card)
    (hW : ∀ i,0≤P.W i n ∧ P.W i n≤P.Wmax n) (hM : 0≤P.Wmax n)
    (hSpos : 0<P.exceptional ε n) (hbudget : η*(P.J n/P.L n)≤budget)
    (ordinary : ∀ (g : GridDraw Z (fun i=>P.b i.castSucc n)) (G : RetainedGrid F g) (S : Finset X),
      (Fintype.card X:ℝ)/(P.g n*P.loss n)≤(S.card:ℝ) →
      (∀ x∈S,(GridRowColumns G x).card=P.T0 n) →
      (∀ x∈S,(P.exceptionalNeighbors ε n G S x).card<P.exceptional ε n) →
      ∃ B : GridBox X Y Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧ B.cost (fun i=>P.W i n)≤(U.card:ℝ)*budget) :
    ∃ B : GridBox X Y Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧
      B.cost (fun i=>P.W i n)≤(U.card:ℝ)*budget := by
  classical
  obtain ⟨g,G,S,hsize,hrows,_,hcommon⟩ := P.actual_grid_of_parameters Q n he hL F hF hR hRN hr hZ hFsize
  by_cases hlarge : ∃ x∈S,P.exceptional ε n≤(P.exceptionalNeighbors ε n G S x).card
  · obtain ⟨x,hx,hx'⟩ := hlarge
    obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hx'
    have hTpos : 0<T.card := hcard ▸ hSpos
    have hne (x' : X) (hx' : x'∈T) : x≠x' :=
      (Finset.mem_filter.mp (hT hx')).2.1
    have hinter (x' : X) (hx' : x'∈T) :
        P.pivotThreshold ε n≤((GridRowColumns G x∩GridRowColumns G x').card:ℝ) :=
      (Finset.mem_filter.mp (hT hx')).2.2.le
    obtain ⟨k,rows,hsub,hrows',cols,hpos,hc⟩ := P.actual_pivot_of_parameters ε η n hp hL hF G x T
      hcard hTpos hr hr0 hM hinter (fun x' hx'=>hcommon x x' (hne x' hx'))
    let U := weightedPivotCovered E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols
    obtain ⟨B,hB,hBc⟩ := grid_pivot_box E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols
      (fun i=>P.W i n) (P.Wmax n) hW
    refine ⟨B,U,Finset.card_pos.mp hpos,hB,?_⟩
    rw [hrows'] at hBc
    apply hBc.trans (hc.trans ?_)
    change η*(P.J n/P.L n)*(U.card:ℝ)≤(U.card:ℝ)*budget
    rw [mul_comm (U.card:ℝ) budget]
    exact mul_le_mul_of_nonneg_right hbudget (by positivity)
  · apply ordinary g G S hsize hrows
    intro x hx
    exact lt_of_not_ge (fun h=>hlarge ⟨x,hx,h⟩)

end SharpSparseBases.WeightedAsymptotic.Parameters
