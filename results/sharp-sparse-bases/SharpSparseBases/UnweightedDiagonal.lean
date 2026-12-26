module
public import SharpSparseBases.UnweightedDiagonalFixed
public import SharpSparseBases.UnweightedDiagonalLabels
public import SharpSparseBases.UnweightedMomentAssembly
import all SharpSparseBases.UnweightedWitness
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy

@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A X Last : Type u} [Fintype A] [DecidableEq A]
variable {d b k : ℕ} {Z : Fin d→Type u}
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

/-- Conditional count of all actual marked second witnesses for a fixed first
marked witness; the paper's diagonal polynomial. -/
theorem diagonal_fixed_marked_bound (T : SolvedTable X A Z Last) (x : X) (a : A)
    (w : MarkedWitness A a d b k) (hk:0<k) (hkb:k≤b) (Q:ℝ) (hQ:1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    (∑ v : MarkedWitness A a d b k,
      uniformProb (fun s => witnessSuccess T x (forgetMark w) s ∧
        witnessSuccess T x (forgetMark v) s))*(Fintype.card Last:ℝ)^k ≤
      overlapLoss d b k (Fintype.card Last) Q *
      overlapSum (Fintype.card A) k ((b:ℝ)^(d+1)/(Fintype.card Last:ℝ)) := by
  classical
  let D := overlapLoss d b k (Fintype.card Last) Q
  let ρ := (b:ℝ)^(d+1)/(Fintype.card Last:ℝ)
  let U : {S:Finset A // S.card=k} := ⟨w.1.val,w.1.property.1⟩
  have hD : 0≤D := by unfold D overlapLoss; split <;> positivity
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  change (∑ v : MarkedWitness A a d b k, _) * _ ≤ _
  rw [Fintype.sum_sigma,Finset.sum_mul]
  calc
    _ ≤ ∑ V : {V : Finset A // V.card=k ∧ a∈V},D*
        ∑ J∈(w.1.val∩V.val).powerset,ρ^(k-J.card) := by
      apply Finset.sum_le_sum
      intro V _
      exact diagonal_fixed_sets_bound T x U ⟨V.val,V.property.1⟩ hk hkb w.2 Q hQ hsize
    _ = D*(∑ V : {V : Finset A // V.card=k ∧ a∈V},∑ J∈(w.1.val∩V.val).powerset,ρ^(k-J.card)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (diagonal_label_sum a w.1.val w.1.property.1 ρ hρ) hD

/-- Actual same-row marked second moment: the only loss relative to the first
moment is the source's D times the smaller of two exponential bounds. -/
theorem unweighted_diagonal_bound (T : SolvedTable X A Z Last) (x : X) (a : A)
    (hk:0<k) (hkb:k≤b) (Q:ℝ) (hQ:1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    uniformMean (fun s : UnweightedSample Z Last b => (rowMarkedCount (k:=k) T x a s)^2) ≤
      rowWitnessMean A Last d b k * overlapLoss d b k (Fintype.card Last) Q *
      min (Real.exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))
      (Real.exp (2*Real.sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Last:ℝ))))) := by
  classical
  let N := (Fintype.card Last:ℝ)
  let D := overlapLoss d b k N Q
  let ρ := (b:ℝ)^(d+1)/N
  let M := min (Real.exp ((k:ℝ)*(Fintype.card A:ℝ)*ρ))
    (Real.exp (2*Real.sqrt ((k:ℝ)*(Fintype.card A:ℝ)*ρ)))
  have hN:0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card Last)
  have hD:0≤D := by unfold D overlapLoss; split <;> positivity
  have hρ:0≤ρ := by dsimp [ρ]; positivity
  have he :
      uniformMean (fun s : UnweightedSample Z Last b => (rowMarkedCount (k:=k) T x a s)^2) =
        ∑ w : MarkedWitness A a d b k,∑ v : MarkedWitness A a d b k,
          uniformProb (fun s => witnessSuccess T x (forgetMark w) s ∧ witnessSuccess T x (forgetMark v) s) := by
    simp only [rowMarkedCount,pow_two,Finset.sum_mul,Finset.mul_sum,uniformMean_sum]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro v _
    unfold uniformProb uniformMean
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases hw:witnessSuccess T x (forgetMark w) s <;>
      by_cases hv:witnessSuccess T x (forgetMark v) s <;> simp [hw,hv]
  rw [he]
  have hf (w : MarkedWitness A a d b k) :
      (∑ v : MarkedWitness A a d b k,uniformProb (fun s=>
        witnessSuccess T x (forgetMark w) s∧witnessSuccess T x (forgetMark v) s)) ≤ D*M/N^k := by
    apply (le_div_iff₀ (pow_pos hN _)).mpr
    exact (diagonal_fixed_marked_bound T x a w hk hkb Q hQ hsize).trans
      (mul_le_mul_of_nonneg_left (diagonal_sum_bound _ _ ρ hρ) hD)
  calc
    _ ≤ ∑ _w : MarkedWitness A a d b k,D*M/N^k := Finset.sum_le_sum fun w _=>hf w
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,markedWitness_card a hk]
      unfold rowWitnessMean D M ρ N; push_cast; ring
end SharpSparseBases
