module
public import SharpSparseBases.AlgorithmDetGrid
public import SharpSparseBases.WeightedGridScale
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d Rn Nn:ℕ} {C:Type} {Z:Fin d→Type}
 [Fintype C] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] {b:Fin d→ℕ}

/-- The source grid lemma through the retained rows, with literal
ceil/floor choices and only the explicit size envelopes from the
manuscript's exponent ledger. The score and pair counts are not premises. -/
theorem ordered_grid_from_power_envelopes {E : C→Finset (GridCell (Fin Rn) (Fin Nn) Z)}
    (order:∀i,List (Z i)) (horder:∀i z,z∈order i) (seed:∀i,Z i)
    (hL : PartialGridLatin E) (F : Finset (GridCell (Fin Rn) (Fin Nn) Z)) (hF : F⊆MarkedCells E)
    (K Q G : ℝ) (hK : (32*(8*(d+2)):ℝ)+8≤K)
    (hRN : (Rn:ℝ)≤K^(100*(d+2))) (hR : 0<Rn)
    (hTlo : K^(100*(d+2)-101)≤(Fintype.card C:ℝ)*Fintype.card (GridIndex b))
    (hThi : (Fintype.card C:ℝ)*Fintype.card (GridIndex b)≤K^(100*(d+2)-99))
    (hQ : 0≤Q) (hQK : Q≤K) (hG : 0<G) (hGK : G≤K)
    (haxis : ∀ i,(K^99:ℝ)≤b i)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/K^(100*(d+2)))
    (hFsize : 8*(Rn:ℝ)*Fintype.card (GridTuple Z)*Fintype.card C/G≤F.card) :
    let T := Fintype.card C*Fintype.card (GridIndex b)
    let Tr : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
    let U := ⌊Tr/(⌈K^25⌉₊:ℝ)⌋₊
    let k := ⌊Tr/(⌈K^25⌉₊:ℝ)/2⌋₊
    let T0 := ⌊Tr/G⌋₊
    let g := gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
      (fullGridSeed (fun i _=>seed i)) (8*(d+2)) ((k:ℚ)^ (8*(d+2))) ((Rn:ℚ)*T)
    let S := retainedOrdered (siteOrder b Nn) (siteOrder_complete b Nn) (List.ofFn id) F g
    let H := trimGrid S (siteOrder b Nn) T0
    let rows := goodRows S T0
    (Rn:ℝ)/G≤(rows.card:ℝ) ∧
    (∀x∈rows,(GridRowColumns H x).card=T0) ∧
    (∀x∉rows,GridRowColumns H x=∅) ∧
    (∀x x',x≠x'→(GridRowColumns H x∩GridRowColumns H x').card≤
      d*U+∑ k:GridIndex b,(gridCommonTupleColumns H x x' k).card) := by
  classical
  let h := d+2
  let a := 8*h
  let R : ℝ := Rn
  let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
  let q := Q/K^(100*h)
  let U0 := T/(⌈K^25⌉₊:ℝ)
  let k := ⌊U0/2⌋₊
  let U := ⌊U0⌋₊
  let T0 := ⌊T/G⌋₊
  have hKp : 0<K := by linarith
  have hTp : 0<T := lt_of_lt_of_le (by positivity) hTlo
  have hTpos : 0<Fintype.card C*Fintype.card (GridIndex b) := by
    dsimp [T] at hTp
    exact_mod_cast hTp
  have hFibre (i : Fin d) : (axisDegree b C i:ℝ)*(b i:ℝ)=T := by
    have he := axisDegree_mul (C:=C) (b:=b) i
    dsimp [T]
    exact_mod_cast (mul_comm _ _).trans he
  have hK' : (32*(8*h):ℝ)+8≤K := by simpa [h] using hK
  obtain ⟨hk,hsize,hone,htwo⟩ := grid_scale_bounds h (by omega) K R T Q G hK'
    (by positivity) hRN hTlo hThi hQ hQK hG hGK (Finset.univ : Finset (Fin d))
    (fun i=>axisDegree b C i) (fun i=>b i)
    (fun i _=>haxis i) (fun i _=>⟨by positivity,hFibre i⟩)
  have hs (i : Fin d) : k+a*(4*axisDegree b C i)≤U+1 := by
    have hh := hsize i (Finset.mem_univ i)
    exact_mod_cast hh
  have hM : 8*R*T/G≤(Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) := by
    have hZp : 0<(Fintype.card (GridTuple Z):ℝ) := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hZp).mpr
    have he := mul_le_mul_of_nonneg_left hFsize (show 0≤(Fintype.card (GridIndex b):ℝ) by positivity)
    dsimp [R,T]
    convert he using 1; ring
  have hscore := grid_score_from_scale R T G q ((Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z))
    (by positivity) hTp.le hG (by unfold q; positivity) a k d h (by omega) hone htwo hM
  have hT0 : (T0:ℝ)≤T/G := Nat.floor_le (by positivity)
  have hT' : ((Fintype.card C*Fintype.card (GridIndex b):ℕ):ℝ)=T := by
    unfold T;push_cast;rfl
  have hh := ordered_grid_from_score order horder seed hL F hF a k U T0 q G
    (by unfold q; positivity) hG hk hR hTpos (by rw [hT']; exact hT0) hZ hs hscore
  exact hh

end SharpSparseBases.Algorithm
