module
public import ChallengeData.WeightedRobustApplications

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

theorem deleted_group_pairs_upper (G : ℕ→Type) [∀ n,Group (G n)] [∀ n,Fintype (G n)]
    [∀ n,DecidableEq (G n)]
    (A : ∀ n,Finset (G n)) (E : ∀ n,↥(A n)→Finset (G n×G n))
    (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hpair : ∀ n a p,p∈E n a→p.1*p.2=a.val)
    (hsize : ∀ n a,c*Fintype.card (G n)≤(E n a).card)
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card/log (Fintype.card (G n):ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ X Y : Finset (G n),
      (∀ a : ↥(A n),∃ p∈E n a,p.1∈X ∧ p.2∈Y) ∧
      ((X.card:ℝ)+Y.card)≤(1+δ)*sparseScale 2 (Fintype.card (G n)) (A n).card := by
  sorry

end SharpSparseBases

