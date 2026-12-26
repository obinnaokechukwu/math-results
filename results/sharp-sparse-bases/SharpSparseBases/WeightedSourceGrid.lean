module
public import SharpSparseBases.WeightedGridAsymptotic
public import SharpSparseBases.WeightedParameters
import Mathlib.Tactic

/-! # Source parameter ledger drives the actual grid theorem -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters

variable {d : ℕ} (P : Parameters d)

/-- Pointwise source envelopes shared by every choice of actual finite
alphabet families at this n. -/
def GridEnvelope (Q : ℕ→ℝ) (n : ℕ) : Prop :=
  let h := d+2
  let K := gridBase h (P.N n)
  (32*(8*(d+2)):ℝ)+8≤K ∧ K^(100*h)=P.N n ∧
  K^25=(P.N n)^((1:ℝ)/(4*h)) ∧
  K^(100*h-101)≤P.T n ∧ P.T n≤K^(100*h-99) ∧
  0<Q n ∧ Q n≤K ∧ 0<P.g n*P.loss n ∧ P.g n*P.loss n≤K ∧
  ∀ i : Fin d,K^99≤P.b i.castSucc n

theorem gridEnvelope_eventual (H : P.InRange) (Q : ℕ→ℝ) (hQ : LogScale P.N Q 0) :
    ∀ᶠ n in atTop,P.GridEnvelope Q n := by
  have hT : LogScale P.N P.T (1-1/((d:ℝ)+2)) := by
    convert P.T_scale H using 1
    push_cast
    have hp : (d:ℝ)+2≠0 := by positivity
    field_simp [hp]
    ring
  have hG : LogScale P.N (fun n=>P.g n*P.loss n) 0 := by simpa using (P.g_scale H).mul (P.loss_scale H)
  have hB (i : Fin d) : LogScale P.N (fun n=>(P.b i.castSucc n:ℝ)) (1/((d:ℝ)+2)) := by
    simpa using P.b_scale H i.castSucc
  exact grid_exponent_envelopes P.N P.T Q (fun n=>P.g n*P.loss n)
    (fun i n=>P.b i.castSucc n) H.N_top hT hQ hG hB

universe u
variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

/-- Actual finite grid at a sufficiently large source parameter.
The only incidence input is the already established dyadic class cell count;
no assumptions of a good grid or moment/collision estimates. -/
theorem actual_grid_of_parameters (Q : ℕ→ℝ) (n : ℕ) (he : P.GridEnvelope Q n)
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (hR : 0<Fintype.card X) (hRN : (Fintype.card X:ℝ)≤P.N n)
    (hr : (Fintype.card C:ℝ)=P.r n)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤F.card) :
    let b : Fin d→ℕ := fun i=>P.b i.castSucc n
    let U := ⌊P.T n/(⌈P.N n^((1:ℝ)/(4*(d+2:ℕ)))⌉₊:ℝ)⌋₊
    ∃ g : GridDraw Z b,∃ G : RetainedGrid F g,∃ S : Finset X,
      (Fintype.card X:ℝ)/(P.g n*P.loss n)≤(S.card:ℝ) ∧
      (∀ x∈S,(GridRowColumns G x).card=P.T0 n) ∧
      (∀ x x',x≠x'→(gridMisalignedColumns G x x').card≤d*U) ∧
      (∀ x x',x≠x'→(GridRowColumns G x∩GridRowColumns G x').card≤
        d*U+∑ k : GridIndex b,(gridCommonTupleColumns G x x' k).card) := by
  classical
  let b : Fin d→ℕ := fun i=>P.b i.castSucc n
  let K := gridBase (d+2) (P.N n)
  have he' := he
  change (32*(8*(d+2)):ℝ)+8≤K ∧ K^(100*(d+2))=P.N n ∧
    K^25=(P.N n)^((1:ℝ)/(4*(d+2:ℕ))) ∧
    K^(100*(d+2)-101)≤P.T n ∧ P.T n≤K^(100*(d+2)-99) ∧
    0<Q n ∧ Q n≤K ∧ 0<P.g n*P.loss n ∧ P.g n*P.loss n≤K ∧
    ∀ i : Fin d,K^99≤b i at he'
  obtain ⟨hK,hN,hceil,hTlo,hThi,hQp,hQK,hGp,hGK,haxis⟩ := he'
  have hT : (Fintype.card C:ℝ)*Fintype.card (GridIndex b)=P.T n := by
    rw [hr,gridIndex_card,Nat.cast_prod]
    rfl
  have h := grid_trimmed_from_power_envelopes (b:=b) hL F hF K (Q n) (P.g n*P.loss n) hK
    (by rw [hN]; exact hRN) hR (by rw [hT]; exact hTlo) (by rw [hT]; exact hThi) hQp.le hQK hGp hGK haxis
    (fun i=>by rw [hN]; exact hZ i)
    (by simpa [hr] using hFsize)
  dsimp only at h
  rw [hT,hceil] at h
  exact h

end SharpSparseBases.WeightedAsymptotic.Parameters
