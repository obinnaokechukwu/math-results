module
public import SharpSparseBases.UnweightedOrdinaryPair
public import SharpSparseBases.UnweightedDiagonal
/-! # Actual marked second-moment proposition (no row-pair estimates assumed). -/
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A]
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Literal Proposition marked second moment. All sampling and overlap
bounds are derived from actual solved-table separate injectivity. -/
theorem markedSecondMoment_verified (T : SolvedTable X A Z Y) (a : A)
    (hk : 0<k) (hkb : k≤b) (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (Q H : ℝ) (S : ℕ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hbad : ∀ x, ((Finset.univ.filter fun y : X=>y≠x ∧ H<overlapTotal T x y).card)<S) :
    let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
    let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
    let D := overlapLoss d b k (Fintype.card Y) Q
    let M := min (exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ))))
      (exp (2*sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ)))))
    let μ := (Fintype.card X:ℝ)*rowWitnessMean A Y d b k
    uniformMean (fun t : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a t)^2)≤
      D*(exp (τ*θ^2*H)*(1+(Fintype.card A:ℝ)/(Fintype.card X:ℝ)*(2*τ*θ+τ^2*θ^2))+
        ((S:ℝ)+1)*M/μ)*μ^2 := by
  classical
  dsimp
  let τ := (Fintype.card Y:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
  let θ := ((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ)
  let D := overlapLoss d b k (Fintype.card Y) Q
  let M := min (exp ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ))))
    (exp (2*sqrt ((k:ℝ)*(Fintype.card A:ℝ)*((b:ℝ)^(d+1)/(Fintype.card Y:ℝ)))))
  have hτ : 0≤τ := by unfold τ; positivity
  have hθ : 0≤θ := by unfold θ; positivity
  have hD : 0≤D := by unfold D overlapLoss; split <;> positivity
  have hM : 0≤M := by unfold M; positivity
  have hν : 0<rowWitnessMean A Y d b k := by
    have hc : 0<((Fintype.card A-1).choose (k-1):ℝ) := by
      exact_mod_cast Nat.choose_pos (show k-1≤Fintype.card A-1 by omega)
    have hb : 0<(b.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkb
    unfold rowWitnessMean
    positivity
  exact markedSecondMoment_of_pairs T a τ θ D M H S hτ hθ hD hM hν hbad
    (fun x y hxy hH=>unweighted_ordinary_pair T x y hxy a hk hkb hkr hr Q H hQ hsize hH)
    (fun x=>unweighted_diagonal_bound T x a hk hkb Q hQ hsize)

end SharpSparseBases
