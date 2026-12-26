module
public import SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Independent retention of finite columns -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Actual retained columns: independently choose one of s values at each column,
and retain it precisely when the value is zero. -/
def retainedColumns {s : ℕ} (hs : 0 < s) (draw : I → Fin s) : Finset I :=
  Finset.univ.filter fun i => draw i = ⟨0,hs⟩

theorem retained_single_prob {s : ℕ} (hs : 0 < s) (i : I) :
    uniformProb (fun draw : I→Fin s => draw i = ⟨0,hs⟩) = 1/(s:ℝ) := by
  classical
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have hp := fixedDraw_prob ({i} : Finset I) (fun _ => (⟨0,hs⟩ : Fin s))
  have hP : (fun draw : I→Fin s => draw i = (⟨0,hs⟩ : Fin s)) =
      (fun draw => ∀ j : {j // j ∈ ({i} : Finset I)}, draw j.val = (⟨0,hs⟩ : Fin s)) := by
    funext draw
    apply propext
    simp
  rw [hP]
  simpa using hp

theorem retained_pair_prob {s : ℕ} (hs : 0 < s) {i j : I} (hij : i ≠ j) :
    uniformProb (fun draw : I→Fin s => draw i = ⟨0,hs⟩ ∧ draw j = ⟨0,hs⟩) = 1/(s:ℝ)^2 := by
  classical
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have hp := fixedDraw_prob ({i,j} : Finset I) (fun _ => (⟨0,hs⟩ : Fin s))
  have hP : (fun draw : I→Fin s => draw i = (⟨0,hs⟩ : Fin s) ∧ draw j = ⟨0,hs⟩) =
      (fun draw => ∀ t : {t // t ∈ ({i,j} : Finset I)}, draw t.val = (⟨0,hs⟩ : Fin s)) := by
    funext draw
    apply propext
    simp
  rw [hP]
  simpa [hij] using hp

theorem uniformMean_sum_finset {Ω : Type*} [Fintype Ω] {J : Type*} (S : Finset J)
    (f : Ω→J→ℝ) :
    uniformMean (fun ω => ∑ j ∈ S,f ω j) = ∑ j ∈ S, uniformMean (fun ω => f ω j) := by
  unfold uniformMean
  rw [Finset.sum_comm,Finset.sum_div]

/-- Expected hit count for an arbitrary specified set of columns. -/
theorem retained_hit_mean {s : ℕ} (hs : 0 < s) (C : Finset I) :
    uniformMean (fun draw : I→Fin s => ((C ∩ retainedColumns hs draw).card : ℝ)) =
      (C.card : ℝ)/s := by
  classical
  have he (draw : I→Fin s) : ((C ∩ retainedColumns hs draw).card : ℝ) =
      ∑ i ∈ C, if draw i = (⟨0,hs⟩ : Fin s) then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    have h : C ∩ retainedColumns hs draw = C.filter fun i => draw i = (⟨0,hs⟩ : Fin s) := by
      ext i; simp [retainedColumns]
    rw [h]
    simp
  simp only [he,uniformMean_sum_finset]
  have hp (i : I) : uniformMean (fun draw : I→Fin s => if draw i = (⟨0,hs⟩ : Fin s) then (1:ℝ) else 0) =
      1/(s:ℝ) := by
    rw [←retained_single_prob hs i]
    unfold uniformProb uniformMean
    congr 1
    apply Finset.sum_congr rfl
    intro draw _
    by_cases h : draw i = (⟨0,hs⟩ : Fin s) <;> simp [h]
  simp [hp,div_eq_mul_inv]

/-- Exact two-hit expectation using independent column draws, with diagonal handled
separately. It is not a claim of independence for repeated labels. -/
theorem retained_hit_second {s : ℕ} (hs : 0 < s) (C : Finset I) :
    uniformMean (fun draw : I→Fin s => (((C ∩ retainedColumns hs draw).card : ℝ)^2)) =
      (C.card : ℝ)/s + (C.card : ℝ)*((C.card:ℝ)-1)/s^2 := by
  classical
  have hpos : 0 < (s:ℝ) := by exact_mod_cast hs
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have he (draw : I→Fin s) : ((C ∩ retainedColumns hs draw).card : ℝ) =
      ∑ i ∈ C, if draw i = (⟨0,hs⟩ : Fin s) then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    have h : C ∩ retainedColumns hs draw = C.filter fun i => draw i = (⟨0,hs⟩ : Fin s) := by
      ext i; simp [retainedColumns]
    rw [h]; simp
  have hsq (draw : I→Fin s) : (((C ∩ retainedColumns hs draw).card : ℝ)^2) =
      ∑ i ∈ C, ∑ j ∈ C, if draw i = (⟨0,hs⟩ : Fin s) ∧ draw j = ⟨0,hs⟩ then (1:ℝ) else 0 := by
    rw [he,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : draw i = (⟨0,hs⟩ : Fin s) <;> by_cases hj : draw j = (⟨0,hs⟩ : Fin s) <;> simp [hi,hj]
  simp only [hsq,uniformMean_sum_finset]
  have hp (i j : I) : uniformMean (fun draw : I→Fin s =>
      if draw i = (⟨0,hs⟩ : Fin s) ∧ draw j = ⟨0,hs⟩ then (1:ℝ) else 0) =
      if i=j then 1/(s:ℝ) else 1/(s:ℝ)^2 := by
    by_cases h : i=j
    · subst j
      simp only [and_self,ite_true]
      rw [←retained_single_prob hs i]
      unfold uniformProb uniformMean
      congr 1
      apply Finset.sum_congr rfl
      intro draw _
      by_cases h' : draw i = (⟨0,hs⟩ : Fin s) <;> simp [h']
    · rw [ite_eq_right h,←retained_pair_prob hs h]
      unfold uniformProb uniformMean
      congr 1
      apply Finset.sum_congr rfl
      intro draw _
      by_cases hi : draw i = (⟨0,hs⟩ : Fin s) <;> by_cases hj : draw j = (⟨0,hs⟩ : Fin s) <;> simp [hi,hj]
  simp only [hp]
  have hsum (i : I) (hi : i∈C) :
      (∑ j ∈ C, if i=j then 1/(s:ℝ) else 1/(s:ℝ)^2) =
        1/(s:ℝ) + ((C.card:ℝ)-1)/s^2 := by
    rw [←Finset.sum_erase_add _ _ hi]
    have he : (∑ j ∈ C.erase i, if i=j then 1/(s:ℝ) else 1/(s:ℝ)^2) =
        ∑ _j ∈ C.erase i, 1/(s:ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1.symm]
    rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hi]
    have hc : 1 ≤ C.card := Finset.card_pos.mpr ⟨i,hi⟩
    push_cast [Nat.cast_sub hc]
    simp only [ite_true]
    ring
  calc
    _ = ∑ _i ∈ C, (1/(s:ℝ) + ((C.card:ℝ)-1)/s^2) := Finset.sum_congr rfl hsum
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- Source retention lower bound j/(2s), via an exact two-hit second moment
rather than the equivalent elementary exponential estimate. -/
theorem retained_some_prob_ge {s : ℕ} (hs : 0 < s) (C : Finset I) (hCs : C.card ≤ s) :
    (C.card : ℝ)/(2*s) ≤ uniformProb (fun draw : I→Fin s => (C ∩ retainedColumns hs draw).Nonempty) := by
  classical
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let Ω := I→Fin s
  let f (draw : Ω) : ℝ := if (C ∩ retainedColumns hs draw).Nonempty then 1 else 0
  let g (draw : Ω) : ℝ := ((C ∩ retainedColumns hs draw).card : ℝ)
  let P := uniformProb (fun draw : Ω => (C ∩ retainedColumns hs draw).Nonempty)
  have hP : uniformMean f = P := by
    unfold P uniformProb uniformMean f
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : (C ∩ retainedColumns hs d).Nonempty <;> simp [h]
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfg (d : Ω) : f d * g d = g d := by
    by_cases h : (C ∩ retainedColumns hs d).Nonempty
    · simp [f,h]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [f,g,he]
  have hf (d : Ω) : (f d)^2 = f d := by by_cases h : (C ∩ retainedColumns hs d).Nonempty <;> simp [f,h]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) f g
  simp only [hfg,hf] at hc
  have hm := retained_hit_mean hs C
  have hm2 := retained_hit_second hs C
  change uniformMean g = (C.card:ℝ)/s at hm
  change uniformMean (fun d => (g d)^2) = _ at hm2
  have hS1 : ∑ d : Ω, g d = ((C.card:ℝ)/s)*(Fintype.card Ω : ℝ) :=
    (div_eq_iff hN.ne').mp hm
  have hS2 : ∑ d : Ω, (g d)^2 = ((C.card:ℝ)/s + (C.card:ℝ)*((C.card:ℝ)-1)/s^2)*(Fintype.card Ω:ℝ) :=
    (div_eq_iff hN.ne').mp hm2
  have hSp : ∑ d : Ω, f d = P*(Fintype.card Ω : ℝ) := (div_eq_iff hN.ne').mp hP
  rw [hS1,hS2,hSp] at hc
  have hca : ((C.card:ℝ)/s)^2 ≤ P*((C.card:ℝ)/s + (C.card:ℝ)*((C.card:ℝ)-1)/s^2) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hN)
    nlinarith only [hc]
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hP₀ : 0 ≤ P := by
    unfold P
    rw [uniformProb_eq_card]
    positivity
  by_cases hC : C.card=0
  · simp [hC,P] at *
    exact hP₀
  have hCp : 0 < (C.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC
  have hCr : (C.card : ℝ) ≤ s := by exact_mod_cast hCs
  have h₂ : (C.card:ℝ)/s + (C.card:ℝ)*((C.card:ℝ)-1)/s^2 ≤ 2*(C.card:ℝ)/s := by
    apply (le_div_iff₀ hsp).mpr
    field_simp
    nlinarith
  have hcb := hca.trans (mul_le_mul_of_nonneg_left h₂ hP₀)
  change (C.card : ℝ)/(2*s) ≤ P
  apply (div_le_iff₀ (by positivity : 0 < 2*(s:ℝ))).mpr
  have hh : (C.card:ℝ)*(C.card:ℝ) ≤ (P*(2*s))*(C.card:ℝ) := by
    field_simp [hsp.ne'] at hcb
    nlinarith only [hcb]
  exact le_of_mul_le_mul_right hh hCp

end SharpSparseBases
