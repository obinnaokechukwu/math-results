module
public import SharpSparseBases.PrimeConsumers
public import SharpSparseBases.IntegerLower

/-! Actual integer-basis consequences of the generic sparse box theorem.
Only the generic upper theorem remains an explicit intermediate premise. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

theorem sparseScale_atTop {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU h (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sparseScale h (N n) (m n)) atTop atTop := by
  have H := sparse_range_lower hh N m hN hm hu hus
  apply (lowerRawBudget_atTop hh (ε:=0) (by norm_num) _ _ _ H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small).congr'
  filter_upwards [hm,hN.eventually_gt_atTop 1] with n hm hn
  rw [lowerRawBudget,lowerCoeff,sparseU_lowerJ (by omega) (by exact_mod_cast hn) hm]
  unfold sparseScale
  ring

/-- The actual finite two-summand unrestricted integer upper on [1,N],
including a possible target 1, follows from genuine prime-side boxes. -/
theorem integer_two_upper_consumer (hupper : SolvedBoxUpper 0)
    (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,1≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Finset ℤ,
      IntBasisCovers 2 (↑((A n).image Int.ofNat)) (↑B) ∧
      (B.card:ℝ)≤(1+δ)*sparseScale 2 (N n) (A n).card := by
  classical
  let S (n : ℕ) := (A n).filter fun a ↦ 2≤a
  let I (n : ℕ) := Finset.Icc 2 (N n)
  let A' (n : ℕ) := padWithin (S n) (I n) (A n).card
  have hr := sparse_m_ratio_zero (h:=2) (by decide) N (fun n ↦ (A n).card) hN hm hu hus
  have hpad : ∀ᶠ n in atTop, S n⊆A' n ∧ (A' n).card=(A n).card := by
    filter_upwards [hA,hN.eventually_ge_atTop 2,hr.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hAn hNn hrn
    apply padWithin_spec
    refine ⟨?_,Finset.card_filter_le _ _,?_⟩
    · intro a ha
      obtain ⟨ha,ha2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_Icc.mpr ⟨ha2,(hAn a ha).2⟩
    · have hNpos : 0<(N n:ℝ) := by linarith
      have hcard : (I n).card=N n-1 := by simp [I]
      rw [hcard]
      have hlt := (div_lt_iff₀ hNpos).mp hrn
      have hle : ((A n).card:ℝ)+1≤N n := by linarith
      have hle' : (A n).card+1≤N n := by exact_mod_cast hle
      omega
  have hA' : ∀ᶠ n in atTop,∀ a∈A' n,2*(0+1)≤a ∧ a≤N n :=
    Eventually.of_forall fun n a ha ↦ Finset.mem_Icc.mp (padWithin_subset _ _ _ ha)
  have hm' : ∀ᶠ n in atTop,0<(A' n).card := by
    filter_upwards [hpad,hm] with n hp hm'; rwa [hp.2]
  have hu' : Tendsto (fun n ↦ primeSparseU 2 (N n) (A' n).card) atTop atTop :=
    hu.congr' (hpad.mono fun n hp ↦ by simp [hp.2])
  have hus' : Tendsto (fun n ↦ primeSparseU 2 (N n) (A' n).card/log (N n:ℝ)) atTop (𝓝 0) :=
    hus.congr' (hpad.mono fun n hp ↦ by simp [hp.2])
  have H := prime_application_consumer hupper N A' hN hA' hm' hu' hus'
  have hs := sparseScale_atTop (h:=2) (by decide) N (fun n ↦ (A n).card) hN hm hu hus
  intro δ hδ
  filter_upwards [H (δ/2) (by positivity),hpad,hA,hs.eventually_ge_atTop (4/δ)] with n hbox hp ha hscale
  obtain ⟨P,D,_,hcov,hcost,_⟩ := hbox
  let Q := (P∪D)∪{0,1}
  let B : Finset ℤ := Q.image Int.ofNat
  refine ⟨B,?_,?_⟩
  · intro a ha'
    obtain ⟨a',ham,rfl⟩ := Finset.mem_image.mp ha'
    by_cases h2 : 2≤a'
    · have hS : a'∈S n := Finset.mem_filter.mpr ⟨ham,h2⟩
      obtain ⟨t,ht,y,hy,he⟩ := hcov a' (hp.1 hS)
      refine ⟨![Int.ofNat (t 0),Int.ofNat y],?_,?_⟩
      · intro i; fin_cases i
        · exact Finset.mem_image.mpr ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ (ht 0)),rfl⟩
        · exact Finset.mem_image.mpr ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _ hy),rfl⟩
      · simp [Fin.sum_univ_two]
        exact_mod_cast (show t 0+y=a' by simpa using he)
    · have he : a'=1 := by have := (ha a' ham).1; omega
      subst a'
      refine ⟨![0,1],?_,by norm_num [Fin.sum_univ_two]⟩
      intro i; fin_cases i
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_union_right _ (by simp),rfl⟩
      · exact Finset.mem_image.mpr ⟨1,Finset.mem_union_right _ (by simp),rfl⟩
  · have hB : B.card≤P.card+D.card+2 := by
      calc
        _ ≤ Q.card := Finset.card_image_le
        _ ≤ (P∪D).card+({0,1}:Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ _ := by simp; have := Finset.card_union_le P D; omega
    have hB' : (B.card:ℝ)≤P.card+D.card+2 := by exact_mod_cast hB
    rw [hp.2] at hcost
    have hscale' : 4≤sparseScale 2 (N n) (A n).card*δ := by
      exact (div_le_iff₀ hδ).mp hscale
    nlinarith

/-- Both directions of the exact printed envelope equivalence. -/
theorem thin_envelope_iff_consumer {e : ℕ} (hupper : SolvedBoxUpper e)
    (f : ℕ→ℝ) (hf : Monotone f) (hf0 : ∀ n,0≤f n) :
    EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n) ↔
    ∀ A : Set ℕ, (∀ a∈A,0<a) → (∀ n,(countUpTo A n:ℝ)≤f n) →
      ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) := by
  constructor
  · intro h A hA hcount
    obtain ⟨B,hcov,hcnt,_⟩ := thin_envelope_sufficient_consumer hupper f h A hA hcount
    exact ⟨B,hcov,hcnt⟩
  · exact thin_envelope_necessary (by omega) f hf hf0

/-- The actual critical floor belongs to the source sparse regime. -/
theorem critical_sparse_regime {h : ℕ} (hh : 2≤h) (N : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) :
    (∀ᶠ n in atTop,0<criticalTargets h (N n)) ∧
    Tendsto (fun n ↦ primeSparseU h (N n) (criticalTargets h (N n))) atTop atTop ∧
    Tendsto (fun n ↦ primeSparseU h (N n) (criticalTargets h (N n))/log (N n:ℝ)) atTop (𝓝 0) := by
  have H := criticalTargets_range hh (fun n ↦ (N n:ℝ)) hN
  have hm : ∀ᶠ n in atTop,0<criticalTargets h (N n) := by
    filter_upwards [H.m_pos] with n hn
    exact_mod_cast hn
  have hhR : 0<(h:ℝ) := by positivity
  have hJ : ∀ᶠ n in atTop, lowerJ h (N n) (criticalTargets h (N n)) 1=
      (h:ℝ)*primeSparseU h (N n) (criticalTargets h (N n)) := by
    filter_upwards [hm,hN.eventually_gt_atTop 1] with n hm' hn
    exact sparseU_lowerJ (by omega) (by exact_mod_cast hn) hm'
  refine ⟨hm,?_,?_⟩
  · apply (H.J_atTop.const_mul_atTop (inv_pos.mpr hhR)).congr'
    filter_upwards [hJ] with n hn
    rw [hn,←mul_assoc,inv_mul_cancel₀ hhR.ne',one_mul]
  · apply (by simpa using H.J_small.const_mul (h:ℝ)⁻¹ : Tendsto
      (fun n ↦ (h:ℝ)⁻¹*(lowerJ h (N n) (criticalTargets h (N n)) 1/log (N n:ℝ))) atTop (𝓝 0)).congr'
    filter_upwards [hJ] with n hn
    rw [hn,←mul_div_assoc,←mul_assoc,inv_mul_cancel₀ hhR.ne',one_mul]

/-- The sparse scale itself (not its floored lower cutoff) has the exact
critical constant. Compare the floor with the unfloored quantity tending
to infinity. -/
theorem critical_sparse_constant {h : ℕ} (hh : 2≤h) (N : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) :
    Tendsto (fun n ↦ sparseScale h (N n) (criticalTargets h (N n))/
        ((N n:ℝ)^((1:ℝ)/h)*log (log (N n:ℝ))/log (N n:ℝ)))
      atTop (𝓝 ((h:ℝ)^2/(h-1:ℕ))) := by
  let X (n : ℕ) := lowerRawBudget h 0 (N n) (criticalTargets h (N n)) 1
  let Q (n : ℕ) : ℝ := lowerBudget h 0 (N n) (criticalTargets h (N n)) 1
  let R (n : ℕ) := (N n:ℝ)^((1:ℝ)/h)*log (log (N n:ℝ))/log (N n:ℝ)
  have H := criticalTargets_range hh (fun n ↦ (N n:ℝ)) hN
  have hX : Tendsto X atTop atTop :=
    lowerRawBudget_atTop hh (ε:=0) (by norm_num) _ _ _ H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small
  have hQ : Tendsto (fun n ↦ Q n/X n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hX
  have hQratio : Tendsto (fun n ↦ Q n/R n) atTop (𝓝 ((h:ℝ)^2/(h-1:ℕ))) := by
    simpa [Q,R] using critical_lower_budget_constant hh (ε:=0) (by norm_num) (fun n ↦ (N n:ℝ)) hN
  have hdiv := hQratio.div hQ (by norm_num)
  rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [hN.eventually_gt_atTop 1,H.m_pos,hX.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hn hm hx hL
  have hm' : 0<criticalTargets h (N n) := by exact_mod_cast hm
  have hQpos : 0<Q n := by
    have hh : 1≤(⌊X n⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ)≤X n by simpa using hx) : 1≤⌊X n⌋₊)
    change 0<(⌊X n⌋₊:ℝ)
    linarith
  change (Q n/R n)/(Q n/X n)=sparseScale h (N n) (criticalTargets h (N n))/R n
  have hscale : X n=sparseScale h (N n) (criticalTargets h (N n)) := by
    unfold X lowerRawBudget lowerCoeff sparseScale
    rw [sparseU_lowerJ (by omega) (by exact_mod_cast hn) hm']
    ring
  have hR : 0<R n := by
    unfold R
    exact div_pos (mul_pos (rpow_pos_of_pos (by linarith) _) (log_pos hL)) (log_pos hn)
  rw [←hscale]
  field_simp [hQpos.ne',hR.ne',(show X n≠0 by linarith)]

end SharpSparseBases
