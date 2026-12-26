module
public import ChallengeData.SparseFullActual

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

universe u

theorem group_critical_typical_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (criticalTargets (e+2) (Fintype.card (G n)))
      (fun S=> (1-ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))≤
            (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n)) ∧
        (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n))≤
          (1+ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ)))) atTop (𝓝 1) := by
  sorry

theorem balanced_sides_lower_probability {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    Tendsto (fun n=>uniformProbability (G n) (m n) (fun S=>
      ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
        ∀ i,((B i).card:ℝ)≤(1-ε)*sparseValue h (Fintype.card (G n)) (m n)/h)) atTop (𝓝 0) := by
  sorry

end SharpSparseBases

