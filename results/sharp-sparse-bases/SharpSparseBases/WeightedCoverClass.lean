module
public import SharpSparseBases.WeightedGridThinning
public import SharpSparseBases.WeightedGridScale
import Mathlib.Tactic

/-! # Literal source thinning and multiplicity-class incidence -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

/-- Actual greedy thinning of every request, followed by the source
dyadic class pigeonhole with the exact P=32A(v+1)^2 cell count. -/
theorem grid_thin_and_class (E : C→Finset (GridCell X Y Z))
    (μ : C→GridCell X Y Z→ℝ) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ)
    (hr : 0<Fintype.card C) (hμ : ∀ c,RequestMass (E c) (μ c))
    (hcoll : ∀ c i,collisionProbability
      (fun j=>gridDelete (X:=X) (Y:=Y) (Z:=Z) j) (E c) (μ c) i≤Δ/V) :
    let A := ((d+2:ℕ):ℝ)^2*Δ
    ∃ E' : C→Finset (GridCell X Y Z), (∀ c,E' c⊆E c) ∧ PartialGridLatin E' ∧
      (∀ c,V/A≤(E' c).card) ∧
      ∃ v : ℕ, 8*V*Fintype.card C/((2:ℝ)^v*(32*A*((v:ℝ)+1)^2))≤
        (dyadicClass E' v).card := by
  classical
  let A := ((d+2:ℕ):ℝ)^2*Δ
  let π := fun j=>gridDelete (X:=X) (Y:=Y) (Z:=Z) j
  let E' := fun c=>greedyLinePack π (E c).toList ∅
  have hM (c : C) : MaximalLinePacking π (E c) (E' c) := greedyLinePack_maximal π (E c)
  have hcard (c : C) : V/A≤(E' c).card :=
    maximalLinePacking_thinning π (E c) (E' c) (μ c) (hμ c)
      (by omega) (hM c) V Δ hV hΔ (hcoll c)
  have hLatin : PartialGridLatin E' := linePacking_grid_partialLatin E' (fun c=>(hM c).2.1)
  have hA : 0<A := by unfold A; positivity
  have hr' : 0<(Fintype.card C:ℝ) := by exact_mod_cast hr
  have hinc : V*(Fintype.card C:ℝ)/A≤∑ c,((E' c).card:ℝ) := by
    calc
      _ = ∑ _c : C,V/A := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun c _=>hcard c)
  obtain ⟨v,hclass⟩ := dyadicClass_cell_count E' _ (by positivity) hinc
  refine ⟨E',fun c=>(hM c).1,hLatin,hcard,v,?_⟩
  exact (by field_simp; ring : 8*V*Fintype.card C/((2:ℝ)^v*(32*A*((v:ℝ)+1)^2))=
    (V*(Fintype.card C:ℝ)/A)/(4*(2:ℝ)^v*((v:ℝ)+1)^2)) ▸ hclass


omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] in
/-- Greedy-relation sizes determine the exact integer A, without
evaluating the supplied distributions or collision parameter. -/
theorem actual_thinning_loss (E : C→Finset (GridCell X Y Z)) (V D : ℝ)
    (hV : 0<V) (hD : 1≤D) (hr : 0<Fintype.card C)
    (hcard : ∀ c,V/D≤(E c).card) :
    ∃ M A : ℕ, (∃ c,(E c).card=M) ∧ (∀ c,M≤(E c).card) ∧
      0<M ∧ A=⌈V/(M:ℝ)⌉₊ ∧ 1≤A ∧ A≤⌈D⌉₊ ∧
      ∀ c,V/(A:ℝ)≤(E c).card := by
  classical
  let S := (Finset.univ : Finset C).image (fun c=>(E c).card)
  have hS : S.Nonempty := by
    have hc : Nonempty C := Fintype.card_pos_iff.mp hr
    exact ⟨(E (Classical.choice hc)).card,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let M := S.min' hS
  have hM : M∈S := Finset.min'_mem _ _
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hM
  have hmin (x : C) : M≤(E x).card :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hD' : 0<D := by linarith
  have hm : V/D≤(M:ℝ) := by rw [←hc]; exact hcard c
  have hm' : 0<(M:ℝ) := (div_pos hV hD').trans_le hm
  let A := ⌈V/(M:ℝ)⌉₊
  have ha : V/(M:ℝ)≤A := Nat.le_ceil _
  have hap : 0<(A:ℝ) := (div_pos hV hm').trans_le ha
  refine ⟨M,A,⟨c,hc⟩,hmin,by exact_mod_cast hm',rfl,by exact_mod_cast hap,?_,?_⟩
  · apply Nat.ceil_mono
    exact (div_le_iff₀ hm').mpr (by have h := (div_le_iff₀ hD').mp hm; nlinarith)
  · intro x
    have hha := (div_le_iff₀ hm').mp ha
    have hh : V≤(M:ℝ)*A := by nlinarith only [hha]
    apply (div_le_iff₀ hap).mpr
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmin x) hap.le)


/-- Exact source A based only on selected representative sizes,
followed by the literal dyadic class for the current request family. -/
theorem grid_thin_exact_class (E : C→Finset (GridCell X Y Z))
    (μ : C→GridCell X Y Z→ℝ) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ)
    (hr : 0<Fintype.card C) (hμ : ∀ c,RequestMass (E c) (μ c))
    (hcoll : ∀ c i,collisionProbability
      (fun j=>gridDelete (X:=X) (Y:=Y) (Z:=Z) j) (E c) (μ c) i≤Δ/V) :
    ∃ (E' : C→Finset (GridCell X Y Z)) (M A v : ℕ),
      (∀ c,E' c⊆E c) ∧ PartialGridLatin E' ∧
      (∃ c,(E' c).card=M) ∧ (∀ c,M≤(E' c).card) ∧ 0<M ∧
      A=⌈V/(M:ℝ)⌉₊ ∧ 1≤A ∧ A≤⌈((d+2:ℕ):ℝ)^2*Δ⌉₊ ∧
      8*V*Fintype.card C/((2:ℝ)^v*(32*(A:ℝ)*((v:ℝ)+1)^2))≤(dyadicClass E' v).card := by
  classical
  obtain ⟨E',hsub,hLatin,hcard,_⟩ := grid_thin_and_class E μ V Δ hV hΔ hr hμ hcoll
  have hD : 1≤((d+2:ℕ):ℝ)^2*Δ := by
    have hd : (1:ℝ)≤(d+2:ℕ) := by exact_mod_cast (show 1≤d+2 by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hΔ
  obtain ⟨M,A,hM,hmin,hMpos,hA,hApos,hAbound,hAcard⟩ :=
    actual_thinning_loss E' V _ hV hD hr hcard
  have ha : 0<(A:ℝ) := by exact_mod_cast hApos
  have hr' : 0<(Fintype.card C:ℝ) := by exact_mod_cast hr
  have hinc : V*(Fintype.card C:ℝ)/A≤∑ c,((E' c).card:ℝ) := by
    calc
      _ = ∑ _c : C,V/A := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun c _=>hAcard c)
  obtain ⟨v,hclass⟩ := dyadicClass_cell_count E' _ (by positivity) hinc
  refine ⟨E',M,A,v,hsub,hLatin,hM,hmin,hMpos,hA,hApos,hAbound,?_⟩
  exact (by field_simp; ring : 8*V*Fintype.card C/((2:ℝ)^v*(32*(A:ℝ)*((v:ℝ)+1)^2))=
    (V*(Fintype.card C:ℝ)/A)/(4*(2:ℝ)^v*((v:ℝ)+1)^2)) ▸ hclass

end SharpSparseBases
