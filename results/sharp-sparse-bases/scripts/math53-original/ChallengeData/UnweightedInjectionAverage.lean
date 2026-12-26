module
public import ChallengeData.WitnessPositionAverage

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

noncomputable def overlapLoss (d b k : ℕ) (N Q : ℝ) : ℝ :=
  if d=0 then 1 else (1+Q^2*N^(1/(2*((d+1):ℝ)))/((b-k+1:ℕ):ℝ))^((d+1)*k*k)

theorem injection_mean_bound (T : SolvedTable X A Z Last) (x y : X)
    (U V : {S : Finset A // S.card=k}) (hkb : k≤b) (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    uniformMean (fun f : Fin (d+1)→({a // a∈U.val} ↪ Fin b) =>
      uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s))) *
      (Fintype.card Last:ℝ)^(2*k) ≤
      overlapLoss d b k (Fintype.card Last) Q *
        matchingPolynomial (fun p : {a // a∈U.val} × {a // a∈V.val} =>
          ((Fintype.card Last:ℝ)/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val) := by
  sorry

end SharpSparseBases

