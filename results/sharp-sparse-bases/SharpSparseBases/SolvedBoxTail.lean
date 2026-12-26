module
public import SharpSparseBases.SolvedGridUpper

/-! Remove harmless all-indices positive-cardinality requirements by an
exact tail reindexing of the eventual sparse box estimate. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

/-- Same source guarantee but with nonempty alphabets at every index. -/
def SolvedBoxUpperNonempty (e : ℕ) : Prop :=
  ∀ (N : ℕ→ℕ) (X A : ℕ→Type) (Z : ℕ→Fin e→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (A n)] [∀ n i,Fintype (Z n i)]
    [∀ n,Nonempty (X n)] [∀ n,Nonempty (A n)] [∀ n i,Nonempty (Z n i)],
    ∀ (T : ∀ n,SolvedTable (X n) (A n) (Z n) (Fin (N n))),
    (∀ n,0<N n) →
    Tendsto (fun n ↦ (N n:ℝ)) atTop atTop →
    (∀ n,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n) →
    Tendsto (fun n ↦ log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) →
    (∀ i,Tendsto (fun n ↦ log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))) atTop atTop →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))/log (N n:ℝ)) atTop (𝓝 0) →
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧ (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (e+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (e+2) (N n) (Fintype.card (A n))

theorem log_card_ratio_eventually_nonempty (N : ℕ→ℕ) (X : ℕ→Type) [∀ n,Fintype (X n)]
    (h : Tendsto (fun n ↦ log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop,Nonempty (X n) := by
  filter_upwards [h.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  apply Fintype.card_pos_iff.mp
  by_contra! hz
  have he : Fintype.card (X n)=0 := by omega
  simp [he] at hn

/-- All eventual source inputs may be reindexed from one common large
threshold, preserving literal dependent alphabet values and target lists. -/
theorem solvedBoxUpper_of_nonempty {e : ℕ} (H : SolvedBoxUpperNonempty e) : SolvedBoxUpper e := by
  classical
  intro N X A Z _ _ _ T hN hcard hx hz hm hu hus δ hδ
  have hX := log_card_ratio_eventually_nonempty N X hx
  have hZ : ∀ᶠ n in atTop,∀ i,Nonempty (Z n i) :=
    eventually_all.2 fun i=>log_card_ratio_eventually_nonempty N (fun n=>Z n i) (hz i)
  have hgood : ∀ᶠ n in atTop,0<N n ∧ Nonempty (X n) ∧ Nonempty (A n) ∧
      (∀ i,Nonempty (Z n i)) ∧ Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n := by
    filter_upwards [hN.eventually_gt_atTop 0,hX,hm,hZ,hcard] with n hn hx hm hz hc
    exact ⟨by exact_mod_cast hn,hx,Fintype.card_pos_iff.mp hm,hz,hc⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 hgood
  let u (n : ℕ) := n+K
  have hU : Tendsto u atTop atTop := tendsto_add_atTop_nat K
  have hKn (n : ℕ) := hK (u n) (by unfold u; omega)
  let P (n : ℕ) : Prop := ∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧ (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (e+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (e+2) (N n) (Fintype.card (A n))
  have hTail : ∀ᶠ n in atTop,P (u n) := @H (fun n=>N (u n)) (fun n=>X (u n)) (fun n=>A (u n)) (fun n=>Z (u n))
    (fun n=>inferInstance) (fun n=>inferInstance) (fun n i=>inferInstance)
    (fun n=>(hKn n).2.1) (fun n=>(hKn n).2.2.1) (fun n i=>(hKn n).2.2.2.1 i)
    (fun n=>T (u n)) (fun n=>(hKn n).1)
    (hN.comp hU) (fun n=>(hKn n).2.2.2.2) (hx.comp hU) (fun i=>(hz i).comp hU)
    (hu.comp hU) (hus.comp hU) δ hδ
  change ∀ᶠ n in atTop,P n
  obtain ⟨L,hL⟩ := eventually_atTop.1 hTail
  filter_upwards [eventually_ge_atTop (L+K)] with n hn
  have hLn : L≤n-K := by omega
  have hEq : u (n-K)=n := by unfold u; omega
  have hh := hL (n-K) hLn
  rwa [hEq] at hh

end SharpSparseBases
