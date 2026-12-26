module
public import SharpSparseBases.UnweightedComponents
public import SharpSparseBases.WitnessIndependence
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Exact isolated-test and full-pair probabilities -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}

/-- Evaluating one actual draw on every intermediate axis gives a tuple of
independent uniform values; the remaining indexed draws are independent. -/
def middleEvalEquiv (pos : Fin d→Fin b) :
    (∀ i : Fin d,Fin b→Z i) ≃ (Tuple Z × (∀ i : Fin d,{j : Fin b // j≠pos i}→Z i)) where
  toFun z := (fun i => z i (pos i),fun i j => z i j.val)
  invFun p i j := if hj:j=pos i then p.1 i else p.2 i ⟨j,hj⟩
  left_inv z := by
    funext i j
    by_cases hj:j=pos i
    · subst j; simp
    · simp [hj]
  right_inv p := by
    apply Prod.ext
    · funext i; simp
    · funext i j; simp [j.property]

theorem middleEval_probability [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    (pos : Fin d→Fin b) (P : Tuple Z→Prop) :
    uniformProb (fun sample : ∀ i : Fin d,Fin b→Z i => P (fun i => sample i (pos i))) =
      uniformProb P := by
  classical
  rw [uniformProb_equiv (middleEvalEquiv pos),uniformProb_prod]
  have he (z : Tuple Z) : (fun r : ∀ i : Fin d,{j : Fin b // j≠pos i}→Z i =>
      P (fun i => (middleEvalEquiv pos).symm (z,r) i (pos i))) = fun _=>P z := by
    funext r
    have h : (fun i => (middleEvalEquiv pos).symm (z,r) i (pos i)) = z := by
      funext i; simp [middleEvalEquiv]
    rw [h]
  change uniformMean (fun z : Tuple Z => uniformProb (fun r : ∀ i : Fin d,{j : Fin b // j≠pos i}→Z i =>
      P (fun i => (middleEvalEquiv pos).symm (z,r) i (pos i)))) = _
  simp only [he]
  unfold uniformProb
  simp only [uniformMean_const]

variable (w₁ w₂ : UnweightedWitness A d b k)

/-- One test's actual last draw is uniform, so its success probability is 1/N. -/
theorem pairTest_single_probability [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [Nonempty Last] [DecidableEq Last]
    (T : SolvedTable X A Z Last) (x y : X) (t : PairTest w₁ w₂) :
    uniformProb (pairTestSuccess w₁ w₂ T x y t) = 1/(Fintype.card Last:ℝ) := by
  classical
  rw [uniformProb_equiv assignmentEquiv,uniformProb_prod]
  let j := pairTestPosition w₁ w₂ t (Fin.last d)
  have he (z : ∀ i : Fin d,Fin b→Z i) :
      (fun l : Fin b→Last => pairTestSuccess w₁ w₂ T x y t (assignmentEquiv.symm (z,l))) =
        fun l => l j = T.F (pairTestRow w₁ w₂ x y t) (pairTestTarget w₁ w₂ t)
          (fun i => z i (pairTestPosition w₁ w₂ t i.castSucc)) := rfl
  change uniformMean (fun z : ∀ i : Fin d,Fin b→Z i =>
      uniformProb (fun l : Fin b→Last => pairTestSuccess w₁ w₂ T x y t (assignmentEquiv.symm (z,l)))) = _
  simp only [he]
  have hp (z : ∀ i : Fin d,Fin b→Z i) :
      uniformProb (fun l : Fin b→Last => l j = T.F (pairTestRow w₁ w₂ x y t)
      (pairTestTarget w₁ w₂ t) (fun i => z i (pairTestPosition w₁ w₂ t i.castSucc))) =
      1/(Fintype.card Last:ℝ) := by
    let v := T.F (pairTestRow w₁ w₂ x y t) (pairTestTarget w₁ w₂ t)
          (fun i => z i (pairTestPosition w₁ w₂ t i.castSucc))
    have hp' := fixedDraw_prob ({j} : Finset (Fin b)) (fun _=>v)
    have he' : (fun l : Fin b→Last => l j=v) =
        fun l => ∀ i : {i // i∈({j}:Finset (Fin b))},l i.val=v := by
      funext l; apply propext; simp
    rw [he']
    simpa using hp'
  simp only [hp,uniformMean_const]

/-- A full pair means equality in every assigned slot (not equality of the
values at distinct sampled positions). -/
def FullTestPair (t q : PairTest w₁ w₂) : Prop :=
  ∀ j,pairTestPosition w₁ w₂ t j=pairTestPosition w₁ w₂ q j

theorem fullTestPair_probability [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [Nonempty Last] [DecidableEq Last]
    (T : SolvedTable X A Z Last) (x y : X) (t q : PairTest w₁ w₂)
    (hfull : FullTestPair w₁ w₂ t q) :
    uniformProb (fun draw => pairTestSuccess w₁ w₂ T x y t draw ∧
      pairTestSuccess w₁ w₂ T x y q draw) =
      overlapG T (pairTestRow w₁ w₂ x y t) (pairTestRow w₁ w₂ x y q)
        (pairTestTarget w₁ w₂ t) (pairTestTarget w₁ w₂ q)/(Fintype.card Last:ℝ) := by
  classical
  rw [uniformProb_equiv assignmentEquiv,uniformProb_prod]
  let j := pairTestPosition w₁ w₂ t (Fin.last d)
  let pos := fun i : Fin d => pairTestPosition w₁ w₂ t i.castSucc
  let Ft := T.F (pairTestRow w₁ w₂ x y t) (pairTestTarget w₁ w₂ t)
  let Fq := T.F (pairTestRow w₁ w₂ x y q) (pairTestTarget w₁ w₂ q)
  have he (z : ∀ i : Fin d,Fin b→Z i) :
      (fun l : Fin b→Last => pairTestSuccess w₁ w₂ T x y t (assignmentEquiv.symm (z,l)) ∧
        pairTestSuccess w₁ w₂ T x y q (assignmentEquiv.symm (z,l))) =
        fun l => l j = Ft (fun i=>z i (pos i)) ∧ l j = Fq (fun i=>z i (pos i)) := by
    funext l
    change (l j=Ft (fun i=>z i (pos i)) ∧ l (pairTestPosition w₁ w₂ q (Fin.last d)) =
      Fq (fun i => z i (pairTestPosition w₁ w₂ q i.castSucc))) = _
    have ht : pairTestPosition w₁ w₂ q (Fin.last d) = j := (hfull (Fin.last d)).symm
    have hm : (fun i => z i (pairTestPosition w₁ w₂ q i.castSucc)) =
      (fun i => z i (pos i)) := funext fun i => congrArg (z i) (hfull i.castSucc).symm
    rw [ht,hm]
  change uniformMean (fun z : ∀ i : Fin d,Fin b→Z i => uniformProb (fun l : Fin b→Last =>
    pairTestSuccess w₁ w₂ T x y t (assignmentEquiv.symm (z,l)) ∧
    pairTestSuccess w₁ w₂ T x y q (assignmentEquiv.symm (z,l)))) = _
  simp only [he]
  have hp (z : ∀ i : Fin d,Fin b→Z i) :
      uniformProb (fun l : Fin b→Last => l j = Ft (fun i=>z i (pos i)) ∧ l j = Fq (fun i=>z i (pos i))) =
      (1/(Fintype.card Last:ℝ))*(if Ft (fun i=>z i (pos i))=Fq (fun i=>z i (pos i)) then 1 else 0) := by
    by_cases h : Ft (fun i=>z i (pos i))=Fq (fun i=>z i (pos i))
    · simp only [h, and_self,ite_true,mul_one]
      let v := Fq (fun i=>z i (pos i))
      have hp' := fixedDraw_prob ({j} : Finset (Fin b)) (fun _=>v)
      have he' : (fun l : Fin b→Last => l j=v) =
        fun l => ∀ i : {i // i∈({j}:Finset (Fin b))},l i.val=v := by
        funext l; apply propext; simp
      rw [he']
      simpa using hp'
    · have he' : (fun l : Fin b→Last => l j = Ft (fun i=>z i (pos i)) ∧ l j = Fq (fun i=>z i (pos i))) =
          fun _=>False := funext fun l => propext (iff_false_intro (fun hh => h (hh.1.symm.trans hh.2)))
      rw [he']
      simp [uniformProb,uniformMean_const,h]
  simp only [hp,uniformMean_mul_const]
  have hEq : uniformMean (fun z : ∀ i : Fin d,Fin b→Z i =>
      if Ft (fun i=>z i (pos i))=Fq (fun i=>z i (pos i)) then (1:ℝ) else 0) =
        uniformProb (fun z => Ft z=Fq z) := by
    rw [←middleEval_probability pos (fun z => Ft z=Fq z)]
    unfold uniformProb uniformMean
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : Ft (fun i=>z i (pos i))=Fq (fun i=>z i (pos i)) <;> simp [h]
  rw [hEq]
  unfold overlapG
  change 1/(Fintype.card Last:ℝ)*uniformProb (fun z => Ft z=Fq z) = _
  rw [mul_comm,div_eq_mul_inv,one_mul,div_eq_mul_inv]

end SharpSparseBases
