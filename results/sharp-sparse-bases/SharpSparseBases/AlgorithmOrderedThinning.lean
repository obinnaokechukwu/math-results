module
public import SharpSparseBases.AlgorithmThinning
public import SharpSparseBases.WeightedCoverClass
public import Mathlib.Data.Rat.Floor
import all SharpSparseBases.WeightedThinning
import Mathlib.Tactic

/-! Actual source ordered greedy thinning; A is computed from the
retained cardinalities with integer/rational ceiling, no distribution oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]

def orderedThin (input : Fin C→List (GridCell (Fin R) (Fin N) Z)) :
    Fin C→Finset (GridCell (Fin R) (Fin N) Z) :=
  fun c=>(greedyPackList (fun i=>gridDelete i) (input c) []).toFinset

theorem orderedThin_maximal (input : Fin C→List (GridCell (Fin R) (Fin N) Z)) (c:Fin C) :
    MaximalLinePacking (fun i=>gridDelete i) (input c).toFinset (orderedThin input c) := by
  classical
  unfold orderedThin
  rw [greedyPackList_refines]
  have he : LinePacking (fun i=>gridDelete (X:=Fin R) (Y:=Fin N) (Z:=Z) i) (∅ : Finset (GridCell (Fin R) (Fin N) Z)) := by
    intro i x hx; simp at hx
  obtain ⟨_,hsub,hpack,hmax⟩ := greedy_invariant (fun i=>gridDelete i) (input c) ∅ he
  exact ⟨by simpa using hsub, hpack,fun x hx=>hmax x (by simpa using hx)⟩

theorem orderedThin_partialLatin (input : Fin C→List (GridCell (Fin R) (Fin N) Z)) :
    PartialGridLatin (orderedThin input) :=
  linePacking_grid_partialLatin _ (fun c=>(orderedThin_maximal input c).2.1)

theorem orderedThin_card (input : Fin C→List (GridCell (Fin R) (Fin N) Z))
    (μ:Fin C→GridCell (Fin R) (Fin N) Z→ℝ) (V Δ:ℝ) (hV:0<V) (hΔ:1≤Δ)
    (hμ:∀c,RequestMass (input c).toFinset (μ c))
    (hcoll:∀c i,collisionProbability (fun j=>gridDelete j) (input c).toFinset (μ c) i≤Δ/V) :
    ∀c,V/(((d+2:ℕ):ℝ)^2*Δ)≤(orderedThin input c).card := by
  intro c
  exact maximalLinePacking_thinning _ _ _ _ (hμ c) (by omega) (orderedThin_maximal input c) V Δ hV hΔ (hcoll c)

def representativeMin (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) : ℕ :=
  let S:Finset ℕ:=Finset.univ.image fun c=>(E c).card
  if h:S.Nonempty then S.min' h else 1

def actualA (V:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) : ℕ :=
  ⌈(V:ℚ)/(representativeMin E : ℚ)⌉₊

omit [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)] in
theorem representativeMin_spec (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hC:0<C) :
    (∃ c,(E c).card=representativeMin E) ∧ ∀ c, representativeMin E≤(E c).card := by
  let S:Finset ℕ:=Finset.univ.image fun c=>(E c).card
  have hS:S.Nonempty:=⟨(E ⟨0,hC⟩).card,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hm : representativeMin E=S.min' hS := by simp [representativeMin,S,hS]
  rw [hm]
  obtain ⟨c,_,hc⟩:=Finset.mem_image.mp (Finset.min'_mem S hS)
  exact ⟨⟨c,hc⟩,fun c=>Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)⟩

omit [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)] in
theorem actualA_eq (V:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) :
    actualA V E=⌈(V:ℝ)/((representativeMin E:ℕ):ℝ)⌉₊ := by
  unfold actualA
  rw [←Int.ceil_toNat,←Rat.ceil_cast (α:=ℝ),Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Int.ceil_toNat]

omit [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)] in
theorem actualA_legal (V:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hC:0<C)
    (hV:0<V) (D:ℝ) (hD:1≤D) (hc:∀ c,(V:ℝ)/D≤(E c).card) :
    0<representativeMin E ∧ 1≤actualA V E ∧ actualA V E≤⌈D⌉₊ ∧
      ∀ c,(V:ℝ)/(actualA V E:ℝ)≤(E c).card := by
  obtain ⟨⟨c,he⟩,hmin⟩:=representativeMin_spec E hC
  have hv : 0<(V:ℝ) := by exact_mod_cast hV
  have hd : 0<D := by linarith
  have hm : (V:ℝ)/D≤representativeMin E := he ▸ hc c
  have hp : 0<(representativeMin E:ℝ) := (div_pos hv hd).trans_le hm
  rw [actualA_eq]
  have ha : (V:ℝ)/(representativeMin E:ℝ)≤(⌈(V:ℝ)/(representativeMin E:ℝ)⌉₊:ℝ) := Nat.le_ceil _
  have hap : 0<(⌈(V:ℝ)/(representativeMin E:ℝ)⌉₊:ℝ) := (div_pos hv hp).trans_le ha
  refine ⟨by exact_mod_cast hp,by exact_mod_cast hap,?_,?_⟩
  · apply Nat.ceil_mono
    exact (div_le_iff₀ hp).mpr (by have h:=(div_le_iff₀ hd).mp hm; nlinarith)
  · intro x
    apply (div_le_iff₀ hap).mpr
    have h1:=(div_le_iff₀ hp).mp ha
    have h2:=mul_le_mul_of_nonneg_right (show (representativeMin E:ℝ)≤(E x).card by exact_mod_cast hmin x) hap.le
    nlinarith only [h1,h2]

end SharpSparseBases.Algorithm
