module
public import ChallengeData.SparseFullUpperBridge
public import ChallengeData.SparseCritical
public import ChallengeData.SparseBalancedScale
public import ChallengeData.IntegerApplications

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

universe u

theorem fullLatin_upper_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    FullSparseUpper (e+2) G m (fun n=>(T n).map) := by
  sorry

theorem fullLatin_sharp_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let V : ℕ→ℝ := fun n=>sparseValue (e+2) (Fintype.card (G n)) (m n)
    ∀ c : Bool,
      let cost : ∀ n,Finset (G n)→ℕ := fun n S=>if c then commonMin (T n).map S else boxMin (T n).map S
      Tendsto (fun n=>(worstCosts (m n) (cost n):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(cost n S:ℝ)/V n ∧ (cost n S:ℝ)/V n≤1+ε)) atTop (𝓝 1) := by
  sorry

theorem group_critical_worst_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    Tendsto (fun n=>(worstCostsAtMost (criticalTargets (e+2) (Fintype.card (G n)))
      (groupBasisMin (G:=G n) (e+2)):ℝ)/criticalScale (e+2) (Fintype.card (G n))) atTop
      (𝓝 (((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))) := by
  sorry

theorem fullLatin_balanced_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
      ∃ B : Box (fun _ : Fin (e+2)=>G n),Covers (T n).map B S ∧
        ∀ i,((B i).card:ℝ)≤(1+ε)*sparseValue (e+2) (Fintype.card (G n)) (m n)/(e+2:ℕ) := by
  sorry

end SharpSparseBases

