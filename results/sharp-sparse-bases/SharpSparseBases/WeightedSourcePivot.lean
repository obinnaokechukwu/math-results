module
public import SharpSparseBases.WeightedPivotAsymptotic
public import SharpSparseBases.WeightedSourceGrid
import Mathlib.Tactic

/-! # Literal source exceptional-pivot parameter consumer -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d : ℕ} (P : Parameters d)

noncomputable def pivotU0 (n : ℕ) : ℝ := P.T n/(⌈P.N n^((1:ℝ)/(4*(d+2:ℕ)))⌉₊:ℝ)
noncomputable def pivotU (n : ℕ) : ℕ := ⌊P.pivotU0 n⌋₊
noncomputable def pivotS (ε : ℝ) (n : ℕ) : ℕ := ⌊Real.sqrt (P.exceptional ε n:ℝ)⌋₊
noncomputable def pivotH (ε : ℝ) (n : ℕ) : ℝ := P.r n*P.N n^(-2*gamma (d:=d) ε)
noncomputable def pivotThreshold (ε : ℝ) (n : ℕ) : ℝ := P.T0 n*P.delta ε n

theorem pivotU_scale (H : P.InRange) :
    LogScale P.N (fun n=>(P.pivotU n:ℝ)) (1-1/((d:ℝ)+2)-1/(4*((d:ℝ)+2))) := by
  let e : ℝ := 1/(4*((d:ℝ)+2))
  have he : 0<e := by unfold e; positivity
  let f := fun n=>P.N n^e
  have hf : LogScale P.N f e := by simpa [f] using (LogScale.self H.N_top).rpow e
  have ht := hf.to_atTop H.N_top he
  have hceil : LogScale P.N (fun n=>(⌈f n⌉₊:ℝ)) e := by
    have h2 := (LogScale.const H.N_top (by norm_num : 0<(2:ℝ))).mul hf
    apply LogScale.squeeze H.N_top hf (by simpa using h2)
    · filter_upwards [hf.1] with n _
      exact Nat.le_ceil _
    · filter_upwards [ht.eventually_ge_atTop 1] with n hn
      have h := Nat.ceil_lt_add_one (show 0≤f n by linarith)
      linarith
  have hT : LogScale P.N P.T (1-1/((d:ℝ)+2)) := by
    convert P.T_scale H using 1
    push_cast
    field_simp
    ring
  have hu : LogScale P.N P.pivotU0 (1-1/((d:ℝ)+2)-e) := by
    convert hT.div hceil using 1
    funext n
    unfold pivotU0 f e
    push_cast
    rfl
  have hp : 0<1-1/((d:ℝ)+2)-e := by
    unfold e
    field_simp
    linarith [show 0≤(d:ℝ) by positivity]
  exact hu.floor H.N_top hp

theorem pivotS_scale (H : P.InRange) {ε : ℝ} (he : 0<ε) :
    LogScale P.N (fun n=>(P.pivotS ε n:ℝ)) (ε/(4*((d:ℝ)+2))) := by
  have h := (P.exceptional_scale H he).rpow (1/2:ℝ)
  have heq : (1/2:ℝ)*(ε/(2*(d+2:ℕ)))=ε/(4*((d:ℝ)+2)) := by push_cast; field_simp; ring
  rw [heq] at h
  have h' : LogScale P.N (fun n=>Real.sqrt (P.exceptional ε n:ℝ)) (ε/(4*((d:ℝ)+2))) := by
    simpa only [Real.sqrt_eq_rpow] using h
  exact h'.floor H.N_top (by positivity)

theorem pivotH_scale (H : P.InRange) (ε : ℝ) :
    LogScale P.N (P.pivotH ε) (1/((d:ℝ)+2)-ε/(10*((d:ℝ)+2))) := by
  have hg := (LogScale.self H.N_top).rpow (-2*gamma (d:=d) ε)
  have h := (P.r_scale H).mul hg
  have heq : 1/(d+2:ℕ)+(-2*gamma (d:=d) ε)*1=1/((d:ℝ)+2)-ε/(10*((d:ℝ)+2)) := by
    unfold gamma
    push_cast
    field_simp
    ring
  rw [heq] at h
  exact h

theorem pivotThreshold_scale (H : P.InRange) (ε : ℝ) :
    LogScale P.N (P.pivotThreshold ε) (1-1/((d:ℝ)+2)-ε/(20*((d:ℝ)+2))) := by
  have h := (P.T0_scale H).mul (P.delta_scale H ε)
  have heq : (d+1:ℕ)/(d+2:ℕ)+(-gamma (d:=d) ε)=1-1/((d:ℝ)+2)-ε/(20*((d:ℝ)+2)) := by
    unfold gamma
    push_cast
    field_simp
    ring
  rw [heq] at h
  exact h

/-- The actual source exceptional parameters satisfy all arithmetic
conditions and beat any fixed positive fraction of J/L eventually. -/
def PivotEnvelope (ε η : ℝ) (n : ℕ) : Prop :=
  0<P.pivotS ε n ∧ 0<P.pivotH ε n ∧
  (P.pivotS ε n:ℝ)*P.r n≤(P.exceptional ε n:ℝ)*P.pivotH ε n/2 ∧
  P.ell n*P.pivotH ε n<P.pivotThreshold ε n-d*(P.pivotU n:ℝ) ∧
  4/P.pivotH ε n*((P.pivotS ε n:ℝ)+P.Wmax n*(d+P.r n/P.pivotS ε n))≤η*(P.J n/P.L n)

theorem pivotEnvelope_eventual (H : P.InRange) {ε η : ℝ} (he : 0<ε) (he' : ε<1/4) (hη : 0<η) :
    ∀ᶠ n in atTop,P.PivotEnvelope ε η n := by
  let h : ℝ := d+2
  have hh : 2≤h := by dsimp [h]; linarith [show 0≤(d:ℝ) by positivity]
  have hr : LogScale P.N P.r (1/h) := by simpa [h] using P.r_scale H
  have hS : LogScale P.N (fun n=>(P.exceptional ε n:ℝ)) (ε/(2*h)) := by simpa [h] using P.exceptional_scale H he
  have hs := P.pivotS_scale H he
  have hH := P.pivotH_scale H ε
  have hn := pivot_neighbor_count_eventual hh he P.N P.r
    (fun n=>(P.exceptional ε n:ℝ)) (fun n=>(P.pivotS ε n:ℝ)) (P.pivotH ε)
    H.N_top hr hS hs hH
  have hell : LogScale P.N P.ell ((d:ℝ)/((d:ℝ)+2)) := by simpa using P.ell_scale H
  have ht := pivot_common_tuple_eventual d he he' P.N (fun n=>(P.pivotU n:ℝ))
    (P.pivotThreshold ε) P.ell (P.pivotH ε) H.N_top (P.pivotU_scale H)
    (P.pivotThreshold_scale H ε) hell hH
  have hc := pivot_cost_relative_tendsto_zero hh he he' d P.N P.r
    (fun n=>(P.pivotS ε n:ℝ)) (P.pivotH ε) P.Wmax P.L P.J H.N_top H.J_top hr hs hH
    H.max_scale (LogScale.log H.N_top)
  filter_upwards [hn,ht,hs.1,hH.1,hc.eventually_lt_const hη,H.J_top.eventually_gt_atTop 0,
    (LogScale.log H.N_top).1] with n hn' ht' hsp hHp hcost hJp hLp
  change 0<P.L n at hLp
  exact ⟨by exact_mod_cast hsp,hHp,hn',ht',((div_lt_iff₀ (div_pos hJp hLp)).mp hcost).le⟩

section Actual
universe u
variable {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)]

/-- The parameter-certified exceptional branch uses actual retained common
columns, returns to a full original cell tuple, and buys a positive set
of marks at a cost no greater than the requested fraction of J/L. -/
theorem actual_pivot_of_parameters (ε η : ℝ) (n : ℕ) (he : P.PivotEnvelope ε η n)
    {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z (fun i=>P.b i.castSucc n)} (G : RetainedGrid F g)
    (x : X) (S : Finset X) (hS : S.card=P.exceptional ε n) (hSpos : 0<S.card)
    (hr : (Fintype.card C:ℝ)=P.r n) (hr0 : 0<Fintype.card C) (hW : 0≤P.Wmax n)
    (hinter : ∀ x'∈S,P.pivotThreshold ε n≤((GridRowColumns G x∩GridRowColumns G x').card:ℝ))
    (hcommon : ∀ x'∈S,(GridRowColumns G x∩GridRowColumns G x').card≤
      d*P.pivotU n+∑ k : GridIndex (fun i=>P.b i.castSucc n),(gridCommonTupleColumns G x x' k).card) :
    ∃ (k : GridIndex (fun i=>P.b i.castSucc n)) (rows : Finset X), rows⊆S ∧ rows.card=P.pivotS ε n ∧
      ∃ cols : Finset {y // y∈rawPivotColumns F x (gridValue g k)},
        0<(weightedPivotCovered E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols).card ∧
        (P.pivotS ε n:ℝ)+P.Wmax n*(d+(cols.card:ℝ))≤
          η*(P.J n/P.L n)*
            (weightedPivotCovered E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols).card := by
  classical
  let H := P.pivotH ε n
  let J := P.pivotThreshold ε n
  let U := P.pivotU n
  obtain ⟨hs,hH,hcount,hsize,hcost⟩ := he
  have hEll : (Fintype.card (GridIndex (fun i : Fin d=>P.b i.castSucc n)):ℝ)=P.ell n := by
    rw [gridIndex_card,Nat.cast_prod]
    rfl
  have hSpos' : 0<(S.card:ℝ) := by exact_mod_cast hSpos
  have hchoose : ∃ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
      (S.card:ℝ)*H < ∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ) := by
    by_contra! hn
    have hsum : (S.card:ℝ)*(J-d*U)≤∑ x'∈S,∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
        ((gridCommonTupleColumns G x x' k).card:ℝ) := by
      calc
        _ = ∑ _x'∈S,(J-d*U) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun x' hx'=>by
          have hh : ((GridRowColumns G x∩GridRowColumns G x').card:ℝ)≤
            d*U+∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
              ((gridCommonTupleColumns G x x' k).card:ℝ) := by
            dsimp [U]
            exact_mod_cast hcommon x' hx'
          linarith only [hh,hinter x' hx'])
    rw [Finset.sum_comm] at hsum
    have hb : (∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
        ∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ))≤
        ∑ _k : GridIndex (fun i : Fin d=>P.b i.castSucc n),(S.card:ℝ)*H :=
      Finset.sum_le_sum (fun k _=>hn k)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hEll] at hb
    have hh := mul_lt_mul_of_pos_left hsize hSpos'
    dsimp [H,J,U] at *
    nlinarith only [hsum,hb,hh]
  obtain ⟨k,hk⟩ := hchoose
  obtain ⟨rows,hrows,hcard,cols,hpos,hc⟩ := exceptional_weighted_pivot hL hF G x S k H (P.Wmax n)
    hH hW hr0 hs hk.le (by rw [hr,hS]; exact hcount)
  refine ⟨k,rows,hrows,hcard,cols,hpos,hc.trans ?_⟩
  rw [hr]
  exact mul_le_mul_of_nonneg_right hcost (by positivity)

end Actual
end SharpSparseBases.WeightedAsymptotic.Parameters
