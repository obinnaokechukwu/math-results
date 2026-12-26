module
public import SharpSparseBases.AlgorithmDetScale
public import SharpSparseBases.AlgorithmTrialParameters
public import SharpSparseBases.WeightedSourcePivot
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

set_option maxHeartbeats 800000 in
theorem ordered_grid_source (P:Parameters d) (Q:ℕ→ℝ) (n:ℕ)
    (he:P.GridEnvelope Q n) (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (hL:PartialGridLatin (fun c:↥remaining=>E c.val))
    (hR:0<R) (hRN:(R:ℝ)≤P.N n)
    (hr:(remaining.card:ℝ)=P.r n) (hZ:∀i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize:8*(R:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤
      (dyadicClass (restrictRemaining E remaining) (P.v n)).card)
    (globalN A:ℕ) (hN0:0<globalN) (hglobal:(globalN:ℝ)=P.N n)
    (hA:(A:ℝ)=P.A n) :
    let b:Fin d→ℕ:=fun i=>P.b i.castSucc n
    let F:=dyadicClass (restrictRemaining E remaining) (P.v n)
    let mult:=2^P.v n
    let T:=remaining.card*∏i,b i
    let T0:=T/(mult*(32*A*(P.v n+1)^2))
    let a:=8*(d+2)
    let B:ℚ:=((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
    let g:=gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
      (fullGridSeed (fun i _=>seed i)) a B ((R:ℚ)*T)
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T0
    let rows:=goodRows S T0
    let U:=⌊P.T n/(⌈P.N n^((1:ℝ)/(4*(d+2:ℕ)))⌉₊:ℝ)⌋₊
    T0=P.T0 n ∧ (R:ℝ)/(P.g n*P.loss n)≤(rows.card:ℝ) ∧
    (∀x∈rows,(GridRowColumns G x).card=P.T0 n) ∧
    (∀x∉rows,GridRowColumns G x=∅) ∧
    (∀x x',x≠x'→(GridRowColumns G x∩GridRowColumns G x').card≤
      d*U+∑k:GridIndex b,(gridCommonTupleColumns G x x' k).card) := by
  classical
  let b:Fin d→ℕ:=fun i=>P.b i.castSucc n
  let K:=gridBase (d+2) (P.N n)
  let F:=dyadicClass (restrictRemaining E remaining) (P.v n)
  let T:=remaining.card*∏i,b i
  let mult:ℕ:=2^P.v n
  let loss:ℕ:=32*A*(P.v n+1)^2
  have hF:F⊆MarkedCells (fun c:↥remaining=>E c.val) := by
    unfold F;rw [restrictClass_exact];exact Finset.filter_subset _ _
  change (32*(8*(d+2)):ℝ)+8≤K ∧ K^(100*(d+2))=P.N n ∧
    K^25=(P.N n)^((1:ℝ)/(4*(d+2:ℕ))) ∧
    K^(100*(d+2)-101)≤P.T n ∧ P.T n≤K^(100*(d+2)-99) ∧
    0<Q n ∧ Q n≤K ∧ 0<P.g n*P.loss n ∧ P.g n*P.loss n≤K ∧
    ∀ i:Fin d,K^99≤b i at he
  obtain ⟨hK,hN,hceil,hTlo,hThi,hQp,hQK,hGp,hGK,haxis⟩:=he
  have hTc : (Fintype.card (↥remaining):ℝ)*Fintype.card (GridIndex b)=P.T n := by
    rw [Fintype.card_coe,hr,gridIndex_card,Nat.cast_prod];rfl
  have hT : (T:ℝ)=P.T n := by unfold T;rw [Nat.cast_mul,Nat.cast_prod,hr];rfl
  have hmult : (mult:ℝ)=P.g n := by unfold mult Parameters.g;push_cast;rfl
  have hloss:(loss:ℝ)=P.loss n := by unfold loss Parameters.loss;push_cast;rw [hA]
  have hG : ((mult*loss:ℕ):ℝ)=P.g n*P.loss n := by rw [Nat.cast_mul,hmult,hloss]
  have hGpos : 0<mult*loss := by exact_mod_cast (hG ▸ hGp)
  have hT0 : T/(mult*loss)=P.T0 n := by
    rw [←floor_nat_ratio T _ hGpos,hT,hG];rfl
  have hc : ceilRoot (4*(d+2)) globalN=⌈K^25⌉₊ := by
    rw [ceilRoot_correct _ _ (by positivity) hN0,hglobal,hceil]
    push_cast
    rfl
  have hcp : 0<⌈K^25⌉₊ := by
    have hKp:0<K:=by linarith
    have hh:0<K^25:=by positivity
    exact_mod_cast hh.trans_le (Nat.le_ceil _)
  have hk : T/(2*ceilRoot (4*(d+2)) globalN)=⌊P.T n/(⌈K^25⌉₊:ℝ)/2⌋₊ := by
    rw [hc,←floor_half_ratio T _ hcp,hT]
  have hindex:Fintype.card (↥remaining)*Fintype.card (GridIndex b)=T:=by
    unfold T;rw [Fintype.card_coe,gridIndex_card]
  let a:=8*(d+2)
  let k:=T/(2*ceilRoot (4*(d+2)) globalN)
  let U:=P.pivotU n
  let T0:=T/(mult*loss)
  have hK' : (32*(8*((d+2:ℕ):ℝ)):ℝ)+8≤K:=by simpa using hK
  have hFibre (i:Fin d) : (axisDegree b (↥remaining) i:ℝ)*(b i:ℝ)=P.T n := by
    rw [←hTc]
    exact_mod_cast (mul_comm _ _).trans (axisDegree_mul (C:=↥remaining) (b:=b) i)
  have hk' : k=⌊P.T n/(⌈K^25⌉₊:ℝ)/2⌋₊:=hk
  have hU' : U=⌊P.T n/(⌈K^25⌉₊:ℝ)⌋₊:=by unfold U pivotU pivotU0;rw [hceil]
  obtain ⟨hkp,hsize,h1,h2⟩:=grid_scale_bounds (d+2) (by omega) K R (P.T n) (Q n)
    (P.g n*P.loss n) hK' (by positivity) (by rw [hN];exact hRN) hTlo hThi
    hQp.le hQK hGp hGK (Finset.univ:Finset (Fin d)) (fun i=>axisDegree b (↥remaining) i)
    (fun i=>b i) (fun i _=>haxis i) (fun i _=>⟨by positivity,hFibre i⟩)
  have hkp' : 0<k:=hk'.symm ▸ hkp
  have hsize' (i:Fin d):k+a*(4*axisDegree b (↥remaining) i)≤U+1:=by
    rw [hk',hU']
    exact_mod_cast hsize i (Finset.mem_univ i)
  have hM :8*(R:ℝ)*P.T n/(P.g n*P.loss n)≤
      (Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) := by
    have hZp:0<(Fintype.card (GridTuple Z):ℝ):=by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hZp).mpr
    have hf := mul_le_mul_of_nonneg_left hFsize (show 0≤(Fintype.card (GridIndex b):ℝ) by positivity)
    have hTc' := hTc
    rw [Fintype.card_coe,hr] at hTc'
    rw [←hTc']
    convert hf using 1
    ring
  have hscore := grid_score_from_scale R (P.T n) (P.g n*P.loss n) (Q n/P.N n)
    ((Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z))
    (by positivity) (by rw [←hT];positivity) hGp
    (by rw [←hglobal];positivity) a (⌊P.T n/(⌈K^25⌉₊:ℝ)/2⌋₊) d (d+2)
    (by omega) (by simpa [hN] using h1) (by simpa [hN] using h2) hM
  rw [←hk',←hTc] at hscore
  have hKpos:0<K:=by linarith
  have hTpos : 0<Fintype.card (↥remaining)*Fintype.card (GridIndex b):=by
    have hh:0<P.T n:=lt_of_lt_of_le (by positivity) hTlo
    rw [←hTc] at hh
    exact_mod_cast hh
  have hT0bound : (T0:ℝ)≤(Fintype.card (↥remaining)*Fintype.card (GridIndex b):ℕ)/(P.g n*P.loss n):=by
    change ((T/(mult*loss):ℕ):ℝ)≤_
    rw [hT0,Nat.cast_mul,hTc]
    exact Nat.floor_le (div_nonneg (by rw [←hT];positivity) hGp.le)
  have hh:=ordered_grid_from_score (b:=b) order horder seed hL F hF a k U T0 (Q n/P.N n)
    (P.g n*P.loss n) (by rw [←hglobal];positivity) hGp hkp' hR hTpos hT0bound hZ hsize' hscore
  dsimp only at hh
  rw [hindex] at hh
  dsimp only
  obtain ⟨hcount,htrim,hempty,hcommon⟩:=hh
  refine ⟨hT0,hcount,?_,hempty,hcommon⟩
  intro x hx
  exact (htrim x hx).trans hT0

end SharpSparseBases.Algorithm
