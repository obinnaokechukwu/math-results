module
public import SharpSparseBases.WeightedCompleteStep
public import SharpSparseBases.WeightedCoverRestriction
import Mathlib.Tactic

/-! # Actual source one-step cover with all three branches -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d : ℕ} (P : Parameters d)
variable {X C : Type} {Z : Fin d→Type} {N : ℕ}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]
theorem actual_source_step_of_class (Q : ℕ→ℝ) (n : ℕ) (ε η : ℝ)
    (hε : 0<ε) (hε' : ε<1) (hη : 0<η)
    (he : P.GridEnvelope Q n) (hp : P.PivotEnvelope ε η n)
    (R0 : ℕ→ℝ) (heO : P.OrdinaryEnvelope R0 ε n)
    (hR0 : 0<R0 n) (hR0bound : R0 n≤(Fintype.card X:ℝ)/(P.g n*P.loss n))
    {E E' : C→Finset (GridCell X (Fin N) Z)} (hsub : ∀ c,E' c⊆E c) (hL : PartialGridLatin E')
    
    (hR : 0<Fintype.card X) (hRN : (Fintype.card X:ℝ)≤P.N n)
    (hr : (Fintype.card C:ℝ)=P.r n) (hr0 : 0<Fintype.card C)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤(dyadicClass E' (P.v n)).card)
    (hW : ∀ i,0<P.W i n ∧ P.W i n≤P.Wmax n) (hM : 1≤P.Wmax n)
    (hSpos : 0<P.exceptional ε n)
    (hP : 0<P.loss n) (hN : 0<N) (hNval : (N:ℝ)=P.N n)
    (hLp : 0<P.L n) (hJ : 0<P.J n) (hstep : P.J n≤P.stepLog n)
    (hrowprice:1/((1-ε)*P.g n*(P.k ε n:ℝ))≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)
    (hlistprice:((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(32*(P.loss n)^2)))
    (hsingle : 1/(P.L n)^2≤((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n) :
    let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
    ∃ B : GridBox X (Fin N) Z,∃ U : Finset C,U.Nonempty ∧ B.covers E U ∧
      B.cost (fun i=>P.W i n)≤(U.card:ℝ)*budget := by
  classical
  let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
  let F := dyadicClass E' (P.v n)
  have hF : F⊆MarkedCells E' := Finset.filter_subset _ _
  obtain ⟨B,U,hU,hB,hBc⟩ := grid_single_dispatch E' (fun i=>P.W i n)
    (P.Wmax n) (P.L n) budget hM (fun i=>(hW i).2) hLp hsingle (fun _=>
      P.actual_complete_grid_step Q n ε η hε hε' hη he hp R0 heO hR0 hR0bound hL F hF
        (fun _ h=>h) hR hRN hr hr0 hZ hFsize hW (by linarith) hSpos hP hN hNval hLp hJ hstep hrowprice hlistprice)
  exact ⟨B,U,hU,grid_cover_of_subrelations E E' hsub B U hB,hBc⟩


/-- Source cutoff r≤m/(WL²) is a literal finite tail budget,
including the integer floor. -/
theorem source_tail_budget (h : ℕ) (m W L : ℝ) (hm : 0≤m) (hW : 0<W) (hL : 0<L) :
    (⌊m/(W*L^2)⌋₊:ℝ)*(h:ℝ)*W≤(h:ℝ)*m/L^2 := by
  have hfloor : (⌊m/(W*L^2)⌋₊:ℝ)≤m/(W*L^2) := Nat.floor_le (by positivity)
  calc
    _ ≤ (m/(W*L^2))*(h:ℝ)*W := by gcongr
    _ = _ := by field_simp [hW.ne',hL.ne']

/-- The single-cell price fits the exact common charge eventually
once J≥1 and L→∞; this pointwise version uses only J L≥1. -/
theorem source_single_price (n : ℕ) (ε η : ℝ) (hη : 0<η)
    (_hε : ε<1) (hL : 0<P.L n) (hJ : 0<P.J n)
    (hstep : P.J n≤P.stepLog n) (hsmall : 1≤η*P.J n*P.L n) :
    1/(P.L n)^2≤((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n := by
  have hC : 0≤(1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ) := by positivity
  have h0 : 0≤P.stepLog n := hJ.le.trans hstep
  calc
    _ ≤ η*P.J n/P.L n := by
      apply (div_le_iff₀ (by positivity : 0<(P.L n)^2)).mpr
      field_simp [hL.ne']
      nlinarith only [hsmall]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith only [mul_le_mul_of_nonneg_left hstep hη.le,mul_nonneg hC h0]

end SharpSparseBases.WeightedAsymptotic.Parameters
