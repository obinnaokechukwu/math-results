module
public import SharpSparseBases.UnweightedOverlap
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Successive integration of private variables, without conditioning on earlier successes -/
@[expose] public section
namespace SharpSparseBases
universe u v w
variable {I : Type u} {α : I → Type v}

noncomputable def splitDraw [DecidableEq I] (i : I) :
    (∀ j,α j) ≃ ((∀ j : {j // j≠i},α j.val) × α i) where
  toFun x := ⟨fun j => x j.val,x i⟩
  invFun p j := if h:j=i then h.symm ▸ p.2 else p.1 ⟨j,h⟩
  left_inv x := by
    funext j
    by_cases h:j=i
    · subst j; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp

theorem splitDraw_same_except [DecidableEq I] (i : I)
    (z : ∀ j : {j // j≠i},α j.val) (a b : α i) :
    ∀ j : I, j≠i → (splitDraw i).symm (z,a) j = (splitDraw i).symm (z,b) j := by
  intro j h
  simp [splitDraw,h]

theorem splitDraw_at [DecidableEq I] (i : I)
    (z : ∀ j : {j // j≠i},α j.val) (a : α i) :
    (splitDraw i).symm (z,a) i = a := by simp [splitDraw]

theorem uniformMean_equiv {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (e : Ω ≃ Λ) (f : Ω → ℝ) :
    uniformMean f = uniformMean (fun l => f (e.symm l)) := by
  unfold uniformMean
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e f _ (fun x => by simp)

theorem uniformProb_equiv {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (e : Ω ≃ Λ) (P : Ω → Prop) :
    uniformProb P = uniformProb (fun l => P (e.symm l)) := by
  classical
  unfold uniformProb
  rw [uniformMean_equiv e]

theorem uniformMean_mul_const {Ω : Type u} [Fintype Ω] (c : ℝ) (f : Ω→ℝ) :
    uniformMean (fun w => c*f w) = c*uniformMean f := by
  unfold uniformMean
  rw [←Finset.mul_sum,mul_div_assoc]

/-- Integrate a private variable over its actual finite alphabet. All other tests
remain constant on this fibre, while the deleted test has at most one satisfying
value. We integrate the inequality rather than conditioning on test success. -/
theorem privateDraw_integrate [Fintype I] [DecidableEq I] [∀ i,Fintype (α i)]
    [∀ i,Nonempty (α i)] (i : I) (P Q : (∀ j,α j) → Prop)
    (hQ : ∀ x y, (∀ j, j≠i → x j = y j) → (Q x ↔ Q y))
    (hP : ∀ x y, (∀ j, j≠i → x j = y j) → P x → P y → x i = y i) :
    uniformProb (fun x => P x ∧ Q x) ≤ (1/(Fintype.card (α i):ℝ))*uniformProb Q := by
  classical
  rw [uniformProb_equiv (splitDraw i),uniformProb_equiv (splitDraw i) Q,uniformProb_prod,uniformProb_prod]
  rw [←uniformMean_mul_const]
  apply uniformMean_mono
  intro z
  let a₀ : α i := Classical.choice inferInstance
  have hconst (a : α i) : Q ((splitDraw i).symm (z,a)) ↔ Q ((splitDraw i).symm (z,a₀)) :=
    hQ _ _ (splitDraw_same_except i z a a₀)
  have hN : 0 < (Fintype.card (α i):ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases hq : Q ((splitDraw i).symm (z,a₀))
  · have hQtrue (a : α i) : Q ((splitDraw i).symm (z,a)) := (hconst a).mpr hq
    have hqe : (fun a => Q ((splitDraw i).symm (z,a))) = fun _ => True :=
      funext fun a => propext (iff_true_intro (hQtrue a))
    rw [hqe]
    have htrue : uniformProb (fun _ : α i => True) = 1 := by
      unfold uniformProb
      simp [uniformMean_const]
    rw [htrue,mul_one]
    unfold uniformProb uniformMean
    apply (div_le_div_iff_of_pos_right hN).mpr
    let _ : DecidableEq (α i) := Classical.decEq _
    refine @sum_indicator_le_one (α i) _ (Classical.decEq _)
      (fun a => P ((splitDraw i).symm (z,a)) ∧ Q ((splitDraw i).symm (z,a)))
      (fun a => Classical.propDecidable _) ?_
    intro a b ha hb
    have hh := hP _ _ (splitDraw_same_except i z a b) ha.1 hb.1
    simpa only [splitDraw_at] using hh
  · have hfalse (a : α i) : ¬ Q ((splitDraw i).symm (z,a)) := fun h => hq ((hconst a).mp h)
    have hqfalse : (fun a => Q ((splitDraw i).symm (z,a))) = fun _ => False :=
      funext fun a => propext (iff_false_intro (hfalse a))
    have hpfalse : (fun a => P ((splitDraw i).symm (z,a)) ∧ Q ((splitDraw i).symm (z,a))) =
        fun _ => False := funext fun a => propext (iff_false_intro (fun h => hfalse a h.2))
    rw [hqfalse,hpfalse]
    unfold uniformProb
    simp [uniformMean_const]

/-- Dropping one indicator is a rigorous inequality. -/
theorem uniformProb_mono {Ω : Type u} [Fintype Ω] {P Q : Ω→Prop}
    (h : ∀ x,P x→Q x) : uniformProb P ≤ uniformProb Q := by
  classical
  unfold uniformProb
  apply uniformMean_mono
  intro x
  by_cases hp : P x
  · simp [hp,h x hp]
  · by_cases hq : Q x <;> simp [hp,hq]

end SharpSparseBases
