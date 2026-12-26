module
public import ChallengeData.WeightedUpper

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic.Parameters

variable {d:ℕ} (P:Parameters d)

theorem weighted_cover_upper_of_source
    (R Q Δ:ℕ→ℝ)
    (hNtop:Tendsto P.N atTop atTop) (hmpos:∀ᶠ n in atTop,0<P.m n)
    (hW:∀i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n)
    (hWscale:∀i,LogScale P.N (P.W i) 0)
    (hmax:∀ᶠ n in atTop,∃i,P.Wmax n=P.W i n)
    (hJ:Tendsto P.J atTop atTop) (hJsmall:Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0))
    (hΔ:∀ᶠ n in atTop,1≤Δ n)
    (hΔsmall:Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0))
    (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0)
    (N:ℕ→ℕ) (X C:ℕ→Type) (Z:ℕ→Fin d→Type)
    [∀n,Fintype (X n)] [∀n,DecidableEq (X n)]
    [∀n,Fintype (C n)] [∀n,DecidableEq (C n)]
    [∀n i,Fintype (Z n i)] [∀n i,DecidableEq (Z n i)] [∀n i,Nonempty (Z n i)]
    (E:∀n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n)))
    (μ:∀ n, C n→GridCell (X n) (Fin (N n)) (Z n)→ℝ)
    (hN:∀n,(N n:ℝ)=P.N n) (hm:∀n,(Fintype.card (C n):ℝ)=P.m n)
    (hRn:∀n,(Fintype.card (X n):ℝ)=R n)
    (hRN:∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤P.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n)
    (hμ:∀n c,RequestMass (E n c) (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability
      (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (X n) (Fin (N n)) (Z n), B.covers (E n) Finset.univ ∧
      B.cost (fun i=>P.W i n)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by
  sorry

end SharpSparseBases.WeightedAsymptotic.Parameters

