module
public import SharpSparseBases.WitnessPrivateDraw
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Independence of events using disjoint sets of actual draw slots -/
@[expose] public section
namespace SharpSparseBases
universe u v
variable {I : Type u} {α : I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,Fintype (α i)] [∀ i,Nonempty (α i)]

theorem uniformProb_independent_slots (S : Finset I) (P Q : (∀ i,α i)→Prop)
    (hP : ∀ x y, (∀ i∈S,x i=y i) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ i∉S,x i=y i) → (Q x ↔ Q y)) :
    uniformProb (fun x => P x ∧ Q x) = uniformProb P * uniformProb Q := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i∈S) α
  let L := ∀ i : {i // i∈S}, α i.val
  let R := ∀ i : {i // i∉S}, α i.val
  let l₀ : L := fun i => Classical.choice inferInstance
  let r₀ : R := fun i => Classical.choice inferInstance
  let P' (l : L) := P (e.symm (l,r₀))
  let Q' (r : R) := Q (e.symm (l₀,r))
  have hp (l : L) (r : R) : P (e.symm (l,r)) ↔ P' l := hP _ _ (fun i hi => by simp [e,hi])
  have hq (l : L) (r : R) : Q (e.symm (l,r)) ↔ Q' r := hQ _ _ (fun i hi => by simp [e,hi])
  have hP' : uniformProb P = uniformProb P' := by
    rw [uniformProb_equiv e,uniformProb_prod]
    have he (l : L) : (fun r : R => P (e.symm (l,r))) = fun _=>P' l :=
      funext (fun r => propext (hp l r))
    change uniformMean (fun l : L => uniformProb (fun r : R => P (e.symm (l,r)))) = _
    simp only [he]
    unfold uniformProb
    have hs (l : L) : uniformMean (fun _ : R => if P' l then (1:ℝ) else 0) =
        if P' l then (1:ℝ) else 0 := uniformMean_const _
    simp only [hs]
  have hQ' : uniformProb Q = uniformProb Q' := by
    rw [uniformProb_equiv e,uniformProb_prod]
    have he (l : L) : (fun r : R => Q (e.symm (l,r))) = Q' :=
      funext (fun r => propext (hq l r))
    change uniformMean (fun l : L => uniformProb (fun r : R => Q (e.symm (l,r)))) = _
    simp only [he,uniformMean_const]
  rw [hP',hQ',uniformProb_equiv e,uniformProb_prod]
  have he (l : L) : (fun r : R => P (e.symm (l,r)) ∧ Q (e.symm (l,r))) =
      fun r => P' l ∧ Q' r := funext (fun r => propext (and_congr (hp l r) (hq l r)))
  change uniformMean (fun l : L => uniformProb (fun r : R => P (e.symm (l,r)) ∧ Q (e.symm (l,r)))) = _
  simp only [he]
  have hmean (l : L) : uniformProb (fun r => P' l ∧ Q' r) =
      (if P' l then 1 else 0)*uniformProb Q' := by
    by_cases h : P' l
    · simp [h]
    · have hh : (fun r => P' l ∧ Q' r) = fun _ => False := funext fun r => by simp [h]
      rw [hh]
      simp [uniformProb,uniformMean_const,h]
  simp only [hmean]
  have hmul : (fun l : L => (if P' l then 1 else 0)*uniformProb Q') =
      fun l => uniformProb Q'*(if P' l then 1 else 0) := funext fun l => mul_comm _ _
  rw [hmul,uniformMean_mul_const]
  unfold uniformProb
  exact mul_comm _ _

end SharpSparseBases
