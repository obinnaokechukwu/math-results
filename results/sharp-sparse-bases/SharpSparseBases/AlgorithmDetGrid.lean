module
public import SharpSparseBases.AlgorithmGridConsequence
public import SharpSparseBases.AlgorithmTrialBounds
import all SharpSparseBases.WeightedGridSelection
import all SharpSparseBases.WeightedGrid
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N:ℕ} {C:Type} {Z:Fin d→Type}
  [Fintype C] [∀ i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
  {b:Fin d→ℕ}

/-- Deterministic conditional score selection plus the actual ordered
retention and trimming implements the finite existence grid lemma. -/
theorem ordered_grid_from_score
    (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀i,Z i)
    {E:C→Finset (GridCell (Fin R) (Fin N) Z)} (hL:PartialGridLatin E)
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (hF:F⊆MarkedCells E)
    (a k U T0:ℕ) (q G:ℝ) (hq:0≤q) (hG:0<G) (hk:0<k)
    (hR:0<R) (hT:0<Fintype.card C*Fintype.card (GridIndex b))
    (hT0:(T0:ℝ)≤(Fintype.card C*Fintype.card (GridIndex b):ℕ)/G)
    (hZ:∀i,1/(Fintype.card (Z i):ℝ)≤q)
    (hsize:∀i,k+a*(4*axisDegree b C i)≤U+1)
    (hscore:
      let RR:ℝ:=R
      let T:ℝ:=(Fintype.card C:ℝ)*Fintype.card (GridIndex b)
      4*RR*T/G≤(Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z)-
        RR*T^2*q-RR*T*(RR^2*d*((T^2*q)^a/(k:ℝ)^a))) :
    let T := Fintype.card C*Fintype.card (GridIndex b)
    let g := gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
      (fullGridSeed (fun i _=>seed i)) a ((k:ℚ)^a) ((R:ℚ)*T)
    let S := retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let H := trimGrid S (siteOrder b N) T0
    let rows := goodRows S T0
    (R:ℝ)/G≤(rows.card:ℝ) ∧
    (∀x∈rows,(GridRowColumns H x).card=T0) ∧
    (∀x∉rows,GridRowColumns H x=∅) ∧
    (∀x x',x≠x'→(GridRowColumns H x∩GridRowColumns H x').card≤
      d*U+∑ k:GridIndex b,(gridCommonTupleColumns H x x' k).card) := by
  classical
  dsimp only
  let T := Fintype.card C*Fintype.card (GridIndex b)
  let g := gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
    (fullGridSeed (fun i _=>seed i)) a ((k:ℚ)^a) ((R:ℚ)*T)
  let S := retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
  let H := trimGrid S (siteOrder b N) T0
  let rows:=goodRows S T0
  have hg := gridChoose_full (fun s=>order s.1) (slotsOrder b) (fun s x=>horder s.1 x)
    (slotsOrder_complete b) F (fun i _=>seed i) a ((k:ℚ)^a) ((R:ℚ)*T)
  have hg' : uniformMean (fun g : GridDraw Z b=>gridScore F g a ((k:ℝ)^a) ((R:ℝ)*T))≤
      gridScore F g a ((k:ℝ)^a) ((R:ℝ)*T) := by
    simpa [g] using hg
  have he := gridScore_mean_ge (b:=b) hL F hF a ((k:ℝ)^a) (by positivity) q hq hZ
  rw [Fintype.card_fin] at he
  dsimp [T] at hg'
  push_cast at hg'
  have hscore' := hscore.trans (he.trans hg')
  have hloss : totalRawSites F g≤totalRetainedSites S+totalWithinCollisions F g := by
    unfold totalRawSites totalRetainedSites totalWithinCollisions
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _=>retainedOrdered_loss (siteOrder b N) (siteOrder_complete b N)
      (List.ofFn id) (fun y=>List.mem_ofFn.mpr ⟨y,rfl⟩) F g x
  have Hpos : 0<4*(R:ℝ)*((Fintype.card C:ℝ)*Fintype.card (GridIndex b))/G := by
    have ht : 0<(T:ℝ) := by exact_mod_cast hT
    unfold T at ht
    push_cast at ht
    exact div_pos (mul_pos (by positivity) ht) hG
  have hc := score_grid_consequence hL F hF a k U _ Hpos hk hsize g S hloss (by simpa using hscore')
  have hTcap (x:Fin R) : (S.sites x).card≤T := by
    apply (Finset.card_le_card (S.sub_raw x)).trans
    unfold T
    rw [gridIndex_card]
    exact rawRowSites_card g hL hF x
  have hcount := goodRows_total_bound S T T0 hTcap
  have hcast : (totalRetainedSites S:ℝ)≤(R:ℝ)*T0+(rows.card:ℝ)*T := by
    rw [Fintype.card_fin] at hcount
    exact_mod_cast hcount
  have hlow : (R:ℝ)/G≤(rows.card:ℝ) := by
    have ht : 0<(T:ℝ) := by exact_mod_cast hT
    have hh := mul_le_mul_of_nonneg_left hT0 (Nat.cast_nonneg R)
    have hh' := hc.1.trans hcast
    change _≤_ at hh'
    have ht' : (T:ℝ)=(Fintype.card C:ℝ)*Fintype.card (GridIndex b) := by unfold T;push_cast;rfl
    rw [←ht'] at hh'
    change (R:ℝ)*T0≤(R:ℝ)*(T/G) at hh
    have hmul : 0≤(R:ℝ)*T/G := by positivity
    rw [←mul_div_assoc] at hh
    rw [show 4*(R:ℝ)*T/G=4*((R:ℝ)*T/G) by ring] at hh'
    have hb : (R:ℝ)*T/G≤(rows.card:ℝ)*T := by linarith only [hh,hh',hmul]
    apply le_of_mul_le_mul_right _ ht
    convert hb using 1
    ring
  obtain ⟨hrows,hempty⟩:=trimGrid_exact S (siteOrder b N) (siteOrder_complete b N) (siteOrder_nodup b N) T0
  refine ⟨hlow,?_,?_,?_⟩
  · intro x hx
    unfold GridRowColumns
    rw [Finset.card_image_of_injOn (H.unique_column x),hrows x hx]
  · intro x hx
    unfold GridRowColumns
    rw [hempty x hx,Finset.image_empty]
  · intro x y hne
    apply grid_common_tuple_count H x y U
    intro i
    exact (Finset.card_le_card (gridBadColumns_mono S H (trimGrid_subset S _ T0) x y i)).trans (hc.2 x y hne i)

end SharpSparseBases.Algorithm
