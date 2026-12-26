module
public import ChallengeData.WordGridBridge
public import ChallengeData.SolvedGridParameters
public import ChallengeData.WeightedUpper

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

open WeightedAsymptotic

theorem bounded_word_families_upper {d : ℕ} (N : ℕ→ℕ) (C : ℕ→Type)
    [∀ n,Fintype (C n)] [∀ n,DecidableEq (C n)]
    (E : ∀ n,C n→Finset (Fin (d+2)→Fin (N n)))
    (c : ℝ) (hc : 0<c) (K : ℕ)
    (hNpos : ∀ n,0<N n)
    (hsize : ∀ n a,c*(N n:ℝ)^(d+1)≤(E n a).card)
    (hK : ∀ n a (i : Fin (d+2)) (p : {j : Fin (d+2) // j≠i}→Fin (N n)),
      ((E n a).filter (fun w=>deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin (N n)) i w=p)).card≤K)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<Fintype.card (C n))
    (hu : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : GridBox (Fin (N n)) (Fin (N n)) (fun _ : Fin d=>Fin (N n)),
      (∀ a : C n,∃ w∈E n a,w 0∈B.rows ∧ (∀ i,w i.castSucc.succ∈B.middle i) ∧
        w (Fin.last (d+1))∈B.last) ∧
      B.cost (fun _=>1)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (C n)) := by
  sorry

end SharpSparseBases

