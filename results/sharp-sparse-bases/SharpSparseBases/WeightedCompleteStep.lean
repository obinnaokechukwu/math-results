module
public import SharpSparseBases.WeightedCoverDispatch
public import SharpSparseBases.WeightedOrdinaryBox
import Mathlib.Tactic

/-! # Complete grid branch, actual exceptional set and ordinary witness consumption -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d : ℕ} (P : Parameters d)
variable {X C : Type} {Z : Fin d→Type} {N : ℕ}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

/-- Complete actual source grid step. The ordinary callback is now
discharged using the marked-witness theorem and actual greedy lists.
Bad includes the diagonal and only the exact exceptional neighbors. -/
theorem actual_complete_grid_step (Q : ℕ→ℝ) (n : ℕ) (ε η : ℝ)
    (hε : 0<ε) (hε' : ε<1) (hη : 0<η)
    (he : P.GridEnvelope Q n) (hp : P.PivotEnvelope ε η n)
    (R0 : ℕ→ℝ) (heO : P.OrdinaryEnvelope R0 ε n)
    (hR0 : 0<R0 n) (hR0bound : R0 n≤(Fintype.card X:ℝ)/(P.g n*P.loss n))
    {E : C→Finset (GridCell X (Fin N) Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X (Fin N) Z)) (hF : F⊆MarkedCells E)
    (hclass : F⊆dyadicClass E (P.v n))
    (hR : 0<Fintype.card X) (hRN : (Fintype.card X:ℝ)≤P.N n)
    (hr : (Fintype.card C:ℝ)=P.r n) (hr0 : 0<Fintype.card C)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤F.card)
    (hW : ∀ i,0<P.W i n ∧ P.W i n≤P.Wmax n) (hM : 0≤P.Wmax n)
    (hSpos : 0<P.exceptional ε n)
    (hP : 0<P.loss n) (hN : 0<N) (hNval : (N:ℝ)=P.N n)
    (hLp : 0<P.L n) (hJ : 0<P.J n) (hstep : P.J n≤P.stepLog n)
    (hrowprice:1/((1-ε)*P.g n*(P.k ε n:ℝ))≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)
    (hlistprice:((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(32*(P.loss n)^2))) :
    let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
    ∃ B : GridBox X (Fin N) Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧
      B.cost (fun i=>P.W i n)≤(U.card:ℝ)*budget := by
  classical
  let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
  have hstep' : 0≤P.stepLog n := hJ.le.trans hstep
  have hbudget : η*(P.J n/P.L n)≤budget := by
    unfold budget
    rw [←mul_div_assoc η]
    apply div_le_div_of_nonneg_right _ hLp.le
    have h0 : 0≤(1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hstep hη.le,mul_nonneg h0 hstep']
  apply P.actual_grid_step_dispatch Q n ε η budget he hp hL F hF hR hRN hr hr0 hZ hFsize
    (fun i=>⟨(hW i).1.le,(hW i).2⟩) hM hSpos hbudget
  intro g G S hsize hrows hsmall
  let Bad (x : ↥S) : Finset ↥S := Finset.univ.filter (fun y=>y.val=x.val ∨ y.val∈P.exceptionalNeighbors ε n G S x.val)
  have hbad (x : ↥S) : (Bad x).card≤P.exceptional ε n+1 := by
    have hsub : (Bad x).image Subtype.val⊆insert x.val (P.exceptionalNeighbors ε n G S x.val) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_insert.mpr (Finset.mem_filter.mp ha).2
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
    exact h.trans ((Finset.card_insert_le _ _).trans (by have hh := hsmall x.val x.property; omega))
  have hinter (x y : ↥S) (hy : y∉Bad x) :
      ((GridRowColumns G x.val∩GridRowColumns G y.val).card:ℝ)≤P.T0 n*P.delta ε n := by
    by_contra! hh
    apply hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases heq : y.val=x.val
    · exact Or.inl heq
    · apply Or.inr
      apply Finset.mem_filter.mpr
      exact ⟨y.property,Ne.symm heq,hh⟩
  obtain ⟨U,B,hU,hB,hc⟩ := P.actual_ordinary_box ε η n hε hε' hη heO hR0 hP hN hNval hLp hJ hstep
    (fun i=>(hW i).1) hrowprice hlistprice hL hF G S hr hr0 (hR0bound.trans hsize) hclass hrows Bad hbad hinter
  exact ⟨B,U,Finset.card_pos.mp hU,hB,by simpa [budget,mul_comm] using hc⟩

end SharpSparseBases.WeightedAsymptotic.Parameters
