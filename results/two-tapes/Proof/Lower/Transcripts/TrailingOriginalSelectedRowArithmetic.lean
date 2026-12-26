module

public import TrailingOriginalAmbientIndexCore

@[expose] public section

namespace TwoTapes.ReplyCutResource

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin f = f 0 + sumFin (fun j => f j.succ) := by
  unfold sumFin
  rw [List.ofFn_succ, List.sum_cons]

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ j, f j ≤ g j) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp only [sumFin, List.ofFn_zero, List.sum_nil, Nat.le_refl]
  | succ n ih =>
    rw [sumFin_succ f, sumFin_succ g]
    exact Nat.add_le_add (h 0) (ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ))

theorem mul_sumFin {n : Nat} (D : Nat) (f : Fin n → Nat) :
    D * sumFin f = sumFin (fun j => D * f j) := by
  induction n with
  | zero => simp only [sumFin, List.ofFn_zero, List.sum_nil, Nat.mul_zero]
  | succ n ih =>
    rw [sumFin_succ f, sumFin_succ (fun j => D * f j), Nat.mul_add, ih (fun j => f j.succ)]

theorem sumFin_const (n c : Nat) : sumFin (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp only [sumFin, List.ofFn_zero, List.sum_nil, Nat.zero_mul]
  | succ n ih =>
    rw [sumFin_succ, Nat.succ_mul]
    change c + sumFin (fun _ : Fin n => c) = n * c + c
    rw [ih, Nat.add_comm]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
  induction n with
  | zero => simp only [sumFin, List.ofFn_zero, List.sum_nil, Nat.zero_add]
  | succ n ih =>
    rw [sumFin_succ (fun j => f j + g j), sumFin_succ f, sumFin_succ g]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    ac_rfl

/-- Exchange the order of two finite sums using only stock lists. -/
theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin (fun i => sumFin (f i)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero =>
    have hRows : sumFin (fun j : Fin m => sumFin (fun i : Fin 0 => f i j)) =
        sumFin (fun _j : Fin m => 0) := by
      apply congrArg (fun a : Fin m → Nat => sumFin a)
      funext j
      simp only [sumFin, List.ofFn_zero, List.sum_nil]
    rw [hRows, sumFin_const, Nat.mul_zero]
    simp only [sumFin, List.ofFn_zero, List.sum_nil]
  | succ n ih =>
    rw [sumFin_succ (fun i : Fin (n + 1) => sumFin (f i))]
    rw [ih (fun i : Fin n => f i.succ)]
    have hCols :
        (fun j : Fin m => sumFin (fun i : Fin (n + 1) => f i j)) =
          fun j => f 0 j + sumFin (fun i : Fin n => f i.succ j) := by
      funext j
      exact sumFin_succ (fun i : Fin (n + 1) => f i j)
    rw [hCols, sumFin_add]

theorem indexed_indicator_weight {samples : Nat} (P : Fin samples → Prop) (w : Nat) :
    sumFin (fun x => @ite Nat (P x) (Classical.propDecidable (P x)) w 0) =
      w * indexEventCount P := by
  rw [indexEventCount, mul_sumFin]
  apply congrArg (fun f : Fin samples → Nat => sumFin f)
  funext x
  by_cases hx : P x
  · simp only [ite_eq_left hx, Nat.mul_one]
  · simp only [ite_eq_right hx, Nat.mul_zero]

theorem indexed_event_count_mono {samples : Nat} {P Q : Fin samples → Prop}
    (h : ∀ x, P x → Q x) : indexEventCount P ≤ indexEventCount Q := by
  unfold indexEventCount
  apply sumFin_le
  intro x
  by_cases hp : P x
  · simp only [ite_eq_left hp, ite_eq_left (h x hp), Nat.le_refl]
  · simp only [ite_eq_right hp, Nat.zero_le]

/-- The event may be dependent on the dropped outcomes. Its mass on the
original population decreases by at most the unconditional dropped mass. -/
theorem indexed_event_loses_at_most_censored_mass {samples : Nat}
    (event missing : Fin samples → Prop) :
    indexEventCount event ≤ indexEventCount (fun x => event x ∧ ¬ missing x) + indexEventCount missing := by
  let remain (x : Fin samples) := event x ∧ ¬ missing x
  let I (P : Fin samples → Prop) (x : Fin samples) := @ite Nat (P x) (Classical.propDecidable (P x)) 1 0
  have hPoint (x : Fin samples) : I event x ≤ I remain x + I missing x := by
    by_cases he : event x
    · by_cases hm : missing x
      · have hNo : ¬ remain x := fun hh => hh.2 hm
        simp only [I, ite_eq_left he, ite_eq_left hm, ite_eq_right hNo, Nat.zero_add, Nat.le_refl]
      · have hKeep : remain x := ⟨he, hm⟩
        simp only [I, ite_eq_left he, ite_eq_left hKeep, ite_eq_right hm, Nat.add_zero, Nat.le_refl]
    · simp only [I, ite_eq_right he, Nat.zero_le]
  change sumFin (I event) ≤ sumFin (I remain) + sumFin (I missing)
  rw [← sumFin_add]
  exact sumFin_le _ _ hPoint

/-- Charging each timeout K gives a directly checkable finite Markov
inequality for its unconditional mass. Successful observations may have
any nonnegative charge. -/
theorem indexed_timeout_markov_from_charge {samples : Nat} (K : Nat)
    (charge : Fin samples → Nat) (missing : Fin samples → Prop)
    (hMiss : ∀ x, missing x → K ≤ charge x) :
    K * indexEventCount missing ≤ sumFin charge := by
  rw [← indexed_indicator_weight missing K]
  apply sumFin_le
  intro x
  by_cases h : missing x
  · simpa only [ite_eq_left h] using hMiss x h
  · simp only [ite_eq_right h, Nat.zero_le]

/-- If initially at least 1/g are accurate and at most 1/(2g) time out,
the surviving accurate observations have at least 1/(2g) of the original
population. No independence of accuracy and timeout is used. -/
theorem indexed_accuracy_survives_censoring {samples : Nat}
    (event missing : Fin samples → Prop) (g : Nat)
    (hAccuracy : samples ≤ g * indexEventCount event)
    (hMissing : (2 * g) * indexEventCount missing ≤ samples) :
    samples ≤ (2 * g) * indexEventCount (fun x => event x ∧ ¬ missing x) := by
  let good := indexEventCount (fun x => event x ∧ ¬ missing x)
  let lost := indexEventCount missing
  have hLoss : indexEventCount event ≤ good + lost := indexed_event_loses_at_most_censored_mass event missing
  have hDouble : samples + samples ≤ (2 * g) * good + (2 * g) * lost := by
    calc
      _ = 2 * samples := (Nat.two_mul _).symm
      _ ≤ 2 * (g * indexEventCount event) := Nat.mul_le_mul_left _ hAccuracy
      _ = (2 * g) * indexEventCount event := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 * g) * (good + lost) := Nat.mul_le_mul_left _ hLoss
      _ = _ := Nat.mul_add _ _ _
  change (2 * g) * lost ≤ samples at hMissing
  change samples ≤ (2 * g) * good
  omega

noncomputable def indexedSelectedErrorCount {samples v : Nat} (wrong : Fin v → Fin samples → Prop)
    (sample : Fin samples) : Nat :=
  indexEventCount (fun i => wrong i sample)

theorem indexed_selected_error_total_by_stage {samples v : Nat} (wrong : Fin v → Fin samples → Prop) :
    sumFin (indexedSelectedErrorCount wrong) = sumFin (fun i => indexEventCount (wrong i)) := by
  exact sumFin_comm (fun x i => @ite Nat (wrong i x) (Classical.propDecidable (wrong i x)) 1 0)

private theorem index_event_count_complement {samples : Nat} (P : Fin samples → Prop) :
    indexEventCount P + indexEventCount (fun x => ¬ P x) = samples := by
  unfold indexEventCount
  rw [← sumFin_add]
  have hEach : (fun x : Fin samples =>
      @ite Nat (P x) (Classical.propDecidable (P x)) 1 0 +
      @ite Nat (¬ P x) (Classical.propDecidable (¬ P x)) 1 0) = fun _ => 1 := by
    funext x
    by_cases h : P x
    · have hh : ¬ ¬ P x := fun hn => hn h
      simp only [ite_eq_left h, ite_eq_right hh, Nat.add_zero]
    · simp only [ite_eq_right h, ite_eq_left h, Nat.zero_add]
  rw [hEach, sumFin_const, Nat.mul_one]

/-- Markov on the number of wrong selected tuples, with arbitrary
dependence between all selected errors. -/
theorem indexed_selected_error_count_markov {samples v : Nat}
    (wrong : Fin v → Fin samples → Prop) (cap denominator numerator : Nat)
    (hMarginal : ∀ i, denominator * indexEventCount (wrong i) ≤ numerator * samples) :
    (denominator * (cap + 1)) * indexEventCount (fun x => cap < indexedSelectedErrorCount wrong x) ≤
      (numerator * v) * samples := by
  let bad (x : Fin samples) := cap < indexedSelectedErrorCount wrong x
  have hPoint (x : Fin samples) :
      @ite Nat (bad x) (Classical.propDecidable (bad x)) (cap + 1) 0 ≤ indexedSelectedErrorCount wrong x := by
    by_cases h : bad x
    · rw [ite_eq_left h]
      have hlt : cap < indexedSelectedErrorCount wrong x := h
      exact Nat.succ_le_of_lt hlt
    · simp only [ite_eq_right h, Nat.zero_le]
  have hSum : (cap + 1) * indexEventCount bad ≤ sumFin (indexedSelectedErrorCount wrong) := by
    rw [← indexed_indicator_weight bad (cap + 1)]
    exact sumFin_le _ _ hPoint
  calc
    _ = denominator * ((cap + 1) * indexEventCount bad) := Nat.mul_assoc _ _ _
    _ ≤ denominator * sumFin (indexedSelectedErrorCount wrong) := Nat.mul_le_mul_left _ hSum
    _ = denominator * sumFin (fun i => indexEventCount (wrong i)) := by rw [indexed_selected_error_total_by_stage]
    _ = sumFin (fun i => denominator * indexEventCount (wrong i)) := mul_sumFin _ _
    _ ≤ sumFin (fun _ : Fin v => numerator * samples) := sumFin_le _ _ hMarginal
    _ = v * (numerator * samples) := sumFin_const _ _
    _ = _ := by ac_rfl

private theorem indexed_selected_accuracy_partition {samples v : Nat}
    (wrong : Fin v → Fin samples → Prop) (cap : Nat) :
    indexEventCount (fun x => cap < indexedSelectedErrorCount wrong x) +
      indexEventCount (fun x => indexedSelectedErrorCount wrong x ≤ cap) = samples := by
  have hEq : (fun x => indexedSelectedErrorCount wrong x ≤ cap) =
      fun x => ¬ (cap < indexedSelectedErrorCount wrong x) := by
    funext x
    exact propext ⟨Nat.not_lt_of_ge, Nat.le_of_not_gt⟩
  rw [hEq]
  exact index_event_count_complement _

/-- For reciprocal bias, all/(G−1) of the original coin sample is accurate
on the selected block. The exact paper threshold is F−E*G at v=2F.
One may take any G with 1/G below the fixed correctness advantage.
No event is conditioned on being accurate or fast. -/
theorem indexed_reciprocal_selected_accuracy_mass {samples : Nat}
    (G E : Nat) (hG : 2 ≤ G) (hE : 0 < E)
    (wrong : Fin (2 * (E * G ^ 2)) → Fin samples → Prop)
    (hMarginal : ∀ i, (2 * G) * indexEventCount (wrong i) ≤ (G - 2) * samples) :
    samples ≤ (G - 1) *
      indexEventCount (fun x => indexedSelectedErrorCount wrong x ≤ E * G ^ 2 - E * G) := by
  let F := E * G ^ 2
  let v := 2 * F
  let gain := E * G
  let cap := F - gain
  let bad := indexEventCount (fun x => cap < indexedSelectedErrorCount wrong x)
  let good := indexEventCount (fun x => indexedSelectedErrorCount wrong x ≤ cap)
  let total := samples
  have hGpos : 0 < G := by omega
  have hF : 0 < F := Nat.mul_pos hE (Nat.pow_pos hGpos)
  have hv : 0 < v := by change 0 < 2 * F; omega
  have hGain : gain ≤ F := by
    change E * G ≤ E * G ^ 2
    rw [Nat.pow_two]
    apply Nat.mul_le_mul_left E
    calc
      G = G * 1 := (Nat.mul_one _).symm
      _ ≤ G * G := Nat.mul_le_mul_left G hGpos
  have hGainWeight : G * gain = F := by
    change G * (E * G) = E * G ^ 2
    rw [Nat.pow_two]
    ac_rfl
  have hCapWeight : G * cap + F = G * F := by
    have hEqual := congrArg (fun x : Nat => G * x) (Nat.sub_add_cancel hGain)
    change G * (cap + gain) = G * F at hEqual
    rwa [Nat.mul_add, hGainWeight] at hEqual
  have hOne : G - 1 + 1 = G := Nat.sub_add_cancel hGpos
  have hOld : (G - 1) * v + v = G * v := by
    calc
      _ = (G - 1 + 1) * v := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [hOne]
  have hNew : (2 * G) * cap + v = G * v := by
    calc
      _ = 2 * (G * cap + F) := by
        change (2 * G) * cap + 2 * F = 2 * (G * cap + F)
        rw [Nat.mul_add 2 (G * cap) F, Nat.mul_assoc 2 G cap]
      _ = _ := by rw [hCapWeight]; change 2 * (G * F) = G * (2 * F); ac_rfl
  have hExact : (G - 1) * v = (2 * G) * cap := Nat.add_right_cancel (hOld.trans hNew.symm)
  have hThreshold : (G - 1) * v ≤ (2 * G) * (cap + 1) := by
    rw [hExact]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hRaw : ((2 * G) * (cap + 1)) * bad ≤ ((G - 2) * v) * total :=
    indexed_selected_error_count_markov wrong cap (2 * G) (G - 2) hMarginal
  have hScaled : ((G - 1) * bad) * v ≤ ((G - 2) * total) * v := by
    calc
      _ = ((G - 1) * v) * bad := by ac_rfl
      _ ≤ ((2 * G) * (cap + 1)) * bad := Nat.mul_le_mul_right _ hThreshold
      _ ≤ ((G - 2) * v) * total := hRaw
      _ = _ := by ac_rfl
  have hBad : (G - 1) * bad ≤ (G - 2) * total := Nat.le_of_mul_le_mul_right hScaled hv
  have hPartition : bad + good = total := indexed_selected_accuracy_partition wrong cap
  have hGood : (G - 1) * bad + (G - 1) * good = (G - 1) * total := by
    rw [← Nat.mul_add (G - 1) bad good, hPartition]
  have hCoeff : (G - 1) * total = (G - 2) * total + total := by
    have hPred : G - 1 = (G - 2) + 1 := by omega
    rw [hPred, Nat.add_mul, Nat.one_mul]
  change total ≤ (G - 1) * good
  omega

/-- The retained actual block-accuracy event after removal of timeouts.
The 2(g−1) denominator is paid once for timeout, not anew for each selected
reply. All counts retain the original finite box population. -/
theorem indexed_reciprocal_selected_accuracy_survives_timeouts {samples : Nat}
    (G E : Nat) (hG : 2 ≤ G) (hE : 0 < E)
    (wrong : Fin (2 * (E * G ^ 2)) → Fin samples → Prop) (missing : Fin samples → Prop)
    (hMarginal : ∀ i, (2 * G) * indexEventCount (wrong i) ≤ (G - 2) * samples)
    (hMissing : (2 * (G - 1)) * indexEventCount missing ≤ samples) :
    samples ≤ (2 * (G - 1)) * indexEventCount
      (fun x => indexedSelectedErrorCount wrong x ≤ E * G ^ 2 - E * G ∧ ¬ missing x) := by
  exact indexed_accuracy_survives_censoring
    (fun x => indexedSelectedErrorCount wrong x ≤ E * G ^ 2 - E * G) missing (G - 1)
    (indexed_reciprocal_selected_accuracy_mass G E hG hE wrong hMarginal) hMissing

end TwoTapes.ReplyCutResource
