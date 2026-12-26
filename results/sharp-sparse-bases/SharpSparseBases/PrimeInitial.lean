module
public import SharpSparseBases.PrimeSmallBlocks
public import SharpSparseBases.ThinBases

/-! Dyadic sum of whole-block prime covers for the small initial targets. -/
@[expose] public section
open scoped BigOperators
open Filter Real
namespace SharpSparseBases

/-- Local prime/shift covers combine by union, with no change in the
number of summands. -/
theorem primeShiftCovers_mono {d : ℕ} {A A' P P' D D' : Set ℕ}
    (h : PrimeShiftCovers d A P D) (hA : A'⊆A) (hP : P⊆P') (hD : D⊆D') :
    PrimeShiftCovers d A' P' D' := by
  intro a ha
  obtain ⟨t,ht,y,hy,hs⟩ := h a (hA ha)
  exact ⟨t,fun i ↦ hP (ht i),y,hD hy,hs⟩

set_option maxHeartbeats 600000 in
/-- Every initial interval [2d,T] is covered with O_h(T^(1/h)log T)
total prime and shift entries. This discharges the small-target step
without using the main sparse-box theorem. -/
theorem prime_initial_interval {d : ℕ} (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ P D : Finset ℕ, (∀ p∈P,p.Prime) ∧
        PrimeShiftCovers d (↑(Finset.Icc (2*d) T)) (↑P) (↑D) ∧
        ((P.card:ℝ)+(D.card))≤C*rootScale (d+1) T*log T := by
  classical
  obtain ⟨C,hC,hblocks⟩ := prime_small_block hd
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.1 hblocks
  let h := d+1
  let q := (2:ℝ)^((h:ℝ)⁻¹)
  have he : 0<(h:ℝ)⁻¹ := by positivity
  have hq : 1<q := one_lt_rpow (by norm_num) he
  have hlarge (j : ℕ) (hj : K₀≤j) : K₀≤2^j :=
    hj.trans j.lt_two_pow_self.le
  let L (j : ℕ) := if hj : K₀≤j then Classical.choose (hK₀ (2^j) (hlarge j hj)) else ∅
  let R (j : ℕ) := if hj : K₀≤j then Classical.choose (Classical.choose_spec (hK₀ (2^j) (hlarge j hj))) else ∅
  have hlocal (j : ℕ) (hj : K₀≤j) :
      (∀ p∈L j,p.Prime) ∧
      PrimeShiftCovers d (↑(Finset.Ioc (2^j) (2*(2^j)))) (↑(L j)) (↑(R j)) ∧
      ((L j).card:ℝ)+(R j).card≤C*rootScale h (2^j)*log (2^j:ℕ) := by
    have hh := Classical.choose_spec (Classical.choose_spec (hK₀ (2^j) (hlarge j hj)))
    simpa [L,R,hj,rootScale,h] using hh
  let D₀ := Finset.range (2^K₀+1)
  let C₀ : ℝ := 1+D₀.card
  refine ⟨C₀+C*q/(q-1),by dsimp [C₀]; positivity,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (max 1 (2^K₀)),ht.eventually_ge_atTop 1] with T hT hlog
  have hT1 : 1<T := (le_max_left _ _).trans_lt hT
  have hT0 : 0<(T:ℝ) := by positivity
  have hlog0 : 0≤log (T:ℝ) := by linarith
  obtain ⟨k,hk,hk'⟩ := exists_dyadic_block hT1
  let F := (Finset.range (k+1)).filter fun j ↦ K₀≤j
  let P : Finset ℕ := {2} ∪ F.biUnion L
  let D : Finset ℕ := D₀ ∪ F.biUnion R
  have hPprime : ∀ p∈P,p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have he : p=2 := Finset.mem_singleton.mp hp
      subst p; exact Nat.prime_two
    · obtain ⟨j,hj,hp'⟩ := Finset.mem_biUnion.mp hp
      exact (hlocal j (Finset.mem_filter.mp hj).2).1 p hp'
  have hcover : PrimeShiftCovers d (↑(Finset.Icc (2*d) T)) (↑P) (↑D) := by
    intro a ha
    obtain ⟨ha2,haT⟩ := Finset.mem_Icc.mp ha
    by_cases ha0 : a≤2^K₀
    · refine ⟨fun _ ↦ 2,fun _ ↦ Finset.mem_union_left _ (Finset.mem_singleton_self 2),a-2*d,?_,?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · simp; omega
    · have ha1 : 1<a := (show 1≤2^K₀ from Nat.one_le_two_pow).trans_lt (lt_of_not_ge ha0)
      obtain ⟨j,hja,haj⟩ := exists_dyadic_block ha1
      have hj0 : K₀≤j := by
        by_contra! hlt
        have hh := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤K₀ by omega)
        omega
      have hjk : j≤k := by
        by_contra! hh
        have hpow : 2^(k+1)≤2^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
        omega
      have hjF : j∈F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj0⟩
      have hlocalA : a∈Finset.Ioc (2^j) (2*(2^j)) := Finset.mem_Ioc.mpr ⟨hja,by simpa [pow_succ,mul_comm] using haj⟩
      obtain ⟨t,ht,y,hy,hs⟩ := (hlocal j hj0).2.1 a hlocalA
      refine ⟨t,fun i ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hjF,ht i⟩),
        y,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hjF,hy⟩),hs⟩
  refine ⟨P,D,hPprime,hcover,?_⟩
  have hPC : P.card≤1+∑ j∈F,(L j).card := (Finset.card_union_le _ _).trans
    (by simp only [Finset.card_singleton]; exact Nat.add_le_add_left Finset.card_biUnion_le _)
  have hDC : D.card≤D₀.card+∑ j∈F,(R j).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcount : ((P.card:ℝ)+D.card)≤C₀+∑ j∈F,(((L j).card:ℝ)+(R j).card) := by
    have hp : (P.card:ℝ)≤1+∑ j∈F,((L j).card:ℝ) := by exact_mod_cast hPC
    have hr : (D.card:ℝ)≤D₀.card+∑ j∈F,((R j).card:ℝ) := by exact_mod_cast hDC
    rw [Finset.sum_add_distrib]
    dsimp [C₀]
    linarith
  have hscale (j : ℕ) : rootScale h (2^j)=q^j := by
    simp only [rootScale,Nat.cast_pow,Nat.cast_ofNat,q]
    rw [← rpow_natCast,← rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have hsum : (∑ j∈F,(((L j).card:ℝ)+(R j).card))≤C*log T*(q^(k+1)/(q-1)) := calc
    _ ≤ ∑ j∈F,C*q^j*log (T:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj0 := (Finset.mem_filter.mp hj).2
      have hjk : j≤k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      have hpow : (2:ℕ)^j≤T := (Nat.pow_le_pow_right (by decide : 0<2) hjk).trans hk.le
      have hlogj := log_le_log (by positivity : 0<((2^j:ℕ):ℝ)) (show ((2^j:ℕ):ℝ)≤T by exact_mod_cast hpow)
      have hh := (hlocal j hj0).2.2
      rw [hscale] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hlogj (by positivity))
    _ ≤ ∑ j∈Finset.range (k+1), C*q^j*log (T:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = C*log (T:ℝ)*(∑ j∈Finset.range (k+1),q^j) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_bound_real hq _) (by positivity)
  have hqk : q^k≤rootScale h T := by
    rw [← hscale]
    unfold rootScale
    exact rpow_le_rpow (by positivity) (by exact_mod_cast hk.le) he.le
  have hqK : q^(k+1)≤q*rootScale h T := by
    rw [pow_succ,mul_comm (q^k) q]
    exact mul_le_mul_of_nonneg_left hqk (by linarith)
  have hsum' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hqK (sub_nonneg.mpr hq.le))
    (show 0≤C*log (T:ℝ) by positivity)
  have hR : 1≤rootScale h T := one_le_rpow (by exact_mod_cast hT1.le) he.le
  have hRlog : 1≤rootScale h T*log (T:ℝ) := by nlinarith
  have hC₀ : C₀≤C₀*rootScale h T*log (T:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hRlog (show 0≤C₀ by dsimp [C₀];positivity)]
  calc
    _ ≤ C₀+∑ j∈F,(((L j).card:ℝ)+(R j).card) := hcount
    _ ≤ C₀+C*log (T:ℝ)*(q*rootScale h T/(q-1)) :=
      add_le_add_right (hsum.trans hsum') _
    _ ≤ C₀*rootScale h T*log T+C*log (T:ℝ)*(q*rootScale h T/(q-1)) := add_le_add_left hC₀ _
    _ = _ := by dsimp [h]; ring

end SharpSparseBases
