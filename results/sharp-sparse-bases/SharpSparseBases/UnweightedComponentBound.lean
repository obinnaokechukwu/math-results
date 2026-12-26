module
public import SharpSparseBases.UnweightedClosed
public import SharpSparseBases.WitnessComponentsPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Source normalized loss for private and closed components -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {A X Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)

omit [DecidableEq A] in
theorem fullPair_slots_eq {t q : PairTest w₁ w₂} (h : FullTestPair w₁ w₂ t q) :
    pairTestSlots w₁ w₂ t = pairTestSlots w₁ w₂ q := by
  classical
  ext s
  cases s with
  | inl p => obtain ⟨i,j⟩ := p; rw [pairTestSlots_inl_iff,pairTestSlots_inl_iff,h i.castSucc]
  | inr j => rw [pairTestSlots_inr_iff,pairTestSlots_inr_iff,h (Fin.last d)]

/-- If a full pair occurs in a connected component, it is the entire component:
every slot already has two endpoints, so it cannot connect to another test. -/
theorem fullPair_is_component (C : Finset (PairTest w₁ w₂))
    (hC : SlotConnected (pairTestSlots w₁ w₂) C)
    (t q : PairTest w₁ w₂) (ht : t∈C) (hq : q∈C) (htq : t≠q)
    (hfull : FullTestPair w₁ w₂ t q) :
    C={t,q} := by
  classical
  have hA : ({t,q}:Finset (PairTest w₁ w₂))⊆C := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h|h
    · exact h.symm ▸ ht
    · exact (Finset.mem_singleton.mp h).symm ▸ hq
  by_contra hne
  have hB : (C\{t,q}).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hA)
  obtain ⟨a,ha,c,hc,i,hi⟩ := hC {t,q} hA (by simp) hB
  have hc' := Finset.mem_sdiff.mp hc
  have hct : t≠c := fun h => hc'.2 (h ▸ Finset.mem_insert_self _ _)
  have hcq : q≠c := fun h => hc'.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ht' : i∈pairTestSlots w₁ w₂ t := by
    rcases Finset.mem_insert.mp ha with he | he
    · rw [←he]; exact (Finset.mem_inter.mp hi).1
    · have he' := Finset.mem_singleton.mp he
      rw [fullPair_slots_eq w₁ w₂ hfull,←he']
      exact (Finset.mem_inter.mp hi).1
  have hq' := fullPair_slots_eq w₁ w₂ hfull ▸ ht'
  exact pairTest_degree_two w₁ w₂ C t ht q hq c hc'.1 htq hct hcq ⟨i,ht',hq',(Finset.mem_inter.mp hi).2⟩

theorem not_closed_private (C : Finset (PairTest w₁ w₂)) (hn : ¬ ClosedPairComponent w₁ w₂ C) :
    ∃ t∈C,∃ i,PrivateSlot (pairTestSlots w₁ w₂) (C.erase t) t i := by
  classical
  unfold ClosedPairComponent at hn
  simp only [Finset.subset_iff] at hn
  push Not at hn
  obtain ⟨t,ht,i,hi,hne⟩ := hn
  refine ⟨t,ht,i,hi,?_⟩
  intro q hq hqi
  have hq' := Finset.mem_erase.mp hq
  have hsub : ({t,q}:Finset (PairTest w₁ w₂)) ⊆ slotEndpoints (pairTestSlots w₁ w₂) C i := by
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · subst a; exact Finset.mem_filter.mpr ⟨ht,hi⟩
    · have he' := Finset.mem_singleton.mp he; subst a
      exact Finset.mem_filter.mpr ⟨hq'.2,hqi⟩
  have hc : 2 ≤ (slotEndpoints (pairTestSlots w₁ w₂) C i).card := by
    simpa [hq'.1.symm] using Finset.card_le_card hsub
  exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)

/-- Scalar part of the exact component bound: closed components are large
enough to pay the single missing factor N, using N^{1/(2d_total)} per edge. -/
theorem closed_component_scalar (v e m : ℕ) (hm : 0<m) (hv : 0<v) (he : v≤2*e)
    (hlarge : 2*m≤e) (N Q : ℝ) (hN : 1≤N) (hQ : 1≤Q) :
    (Q/N)^(v-1)*N^v ≤ (Q^2*N^(1/(2*(m:ℝ))))^e := by
  have hNp : 0<N := zero_lt_one.trans_le hN
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  have hv' : v-1+1=v := by omega
  have heq : (Q/N)^(v-1)*N^v = Q^(v-1)*N := by
    rw [←hv',pow_add,pow_one,Nat.add_sub_cancel,div_pow]
    field_simp [hNp.ne']
  rw [heq,mul_pow]
  have hQle : Q^(v-1) ≤ (Q^2)^e := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hQ (by omega)
  have hmp : 0<2*(m:ℝ) := by positivity
  have hE : 1 ≤ 1/(2*(m:ℝ))*(e:ℝ) := by
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ hmp).mpr
    simpa using (show (2:ℝ)*m ≤ e by exact_mod_cast hlarge)
  have hNle : N ≤ (N^(1/(2*(m:ℝ))))^e := by
    rw [←Real.rpow_mul_natCast hNp.le]
    calc
      N = N^(1:ℝ) := (Real.rpow_one N).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hE
  exact mul_le_mul hQle hNle hNp.le (by positivity)

/-- The private case has no missing N factor. -/
theorem private_component_scalar (v e m : ℕ) (hm : 0<m) (he : v≤2*e)
    (N Q : ℝ) (hN : 1≤N) (hQ : 1≤Q) :
    (Q/N)^v*N^v ≤ (Q^2*N^(1/(2*(m:ℝ))))^e := by
  have hNp : 0<N := zero_lt_one.trans_le hN
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  rw [←mul_pow,div_mul_cancel₀ _ hNp.ne',mul_pow,←pow_mul]
  have hQle : Q^v ≤ Q^(2*e) := pow_le_pow_right₀ hQ he
  have hNle : 1≤(N^(1/(2*(m:ℝ))))^e := one_le_pow₀ (Real.one_le_rpow hN (by positivity))
  exact hQle.trans (le_mul_of_one_le_right (by positivity) hNle)

/-- For every actual nontrivial, non-full component, the normalized probability
cost is at most the source L^e. The private and closed cases are both discharged. -/
theorem pairComponent_nonfull_normalized [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (x y : X) (C : Finset (PairTest w₁ w₂))
    (hConn : SlotConnected (pairTestSlots w₁ w₂) C) (hC : 2≤C.card)
    (hnofull : ∀ t∈C,∀ q∈C,t≠q→¬FullTestPair w₁ w₂ t q)
    (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ) ≤ Q/(Fintype.card Last:ℝ)) :
    uniformProb (fun draw => ∀ t∈C,pairTestSuccess w₁ w₂ T x y t draw) *
      (Fintype.card Last : ℝ)^C.card ≤
      (Q^2*(Fintype.card Last:ℝ)^(1/(2*((d+1):ℝ))))^
        (sharedSlots (pairTestSlots w₁ w₂) C).card := by
  classical
  have hN : 1≤(Fintype.card Last:ℝ) := by exact_mod_cast Fintype.card_pos
  have hNp : 0<(Fintype.card Last:ℝ) := zero_lt_one.trans_le hN
  let p := Q/(Fintype.card Last:ℝ)
  have hp : 0≤p := by dsimp [p]; positivity
  have hl : 1/(Fintype.card Last:ℝ)≤p := div_le_div_of_nonneg_right hQ hNp.le
  have he := connected_card_le_twice_edges (pairTestSlots w₁ w₂) C
    (pairTest_degree_two w₁ w₂ C) hConn hC
  by_cases hclosed : ClosedPairComponent w₁ w₂ C
  · obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0<C.card)
    have hh := pairComponent_closed_bound w₁ w₂ T x y C hConn t ht p hp hsize hl
    have hm := closed_nonfull_edges_ge w₁ w₂ C hclosed ⟨t,ht⟩ hnofull
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    simpa only [p,Nat.cast_add,Nat.cast_one] using
      (closed_component_scalar C.card _ (d+1) (by omega) (by omega) he hm _ _ hN hQ)
  · obtain ⟨t,ht,i,hi⟩ := not_closed_private w₁ w₂ C hclosed
    have hh := pairComponent_private_bound w₁ w₂ T x y C hConn t ht i hi p hp hsize hl
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    simpa only [p,Nat.cast_add,Nat.cast_one] using
      (private_component_scalar C.card _ (d+1) (by omega) he _ _ hN hQ)

end SharpSparseBases
