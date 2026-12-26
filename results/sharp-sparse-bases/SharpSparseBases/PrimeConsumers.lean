module
public import SharpSparseBases.PrimeParameters
public import SharpSparseBases.PrimeInitial

/-! Interfaces and exact consumer bridges for the integer upper
applications. The generic solved-table theorem is an explicit
intermediate premise, to be discharged by the main formalization. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

/-- Actual restricted solved-table upper property. e is the number of
intermediate axes. This is an intermediate interface, not an assumed
theorem of the final paper. -/
def SolvedBoxUpper (e : ℕ) : Prop :=
  ∀ (N : ℕ→ℕ) (X A : ℕ→Type) (Z : ℕ→Fin e→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (A n)] [∀ n i,Fintype (Z n i)],
    ∀ (T : ∀ n,SolvedTable (X n) (A n) (Z n) (Fin (N n))),
    Tendsto (fun n ↦ (N n:ℝ)) atTop atTop →
    (∀ᶠ n in atTop,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n) →
    Tendsto (fun n ↦ log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) →
    (∀ i,Tendsto (fun n ↦ log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) →
    (∀ᶠ n in atTop,0<Fintype.card (A n)) →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))) atTop atTop →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))/log (N n:ℝ)) atTop (𝓝 0) →
    ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧
        (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (e+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (e+2) (N n) (Fintype.card (A n))

/-- Specialize a genuine restricted solved-table upper to actual prime and
shift lists. This bridge preserves the cost and the small last side. -/
theorem prime_box_consumer {e : ℕ} (hupper : SolvedBoxUpper e)
    (N M : ℕ→ℕ) (P A : ℕ→Finset ℕ)
    (hprime : ∀ n p, p∈P n → p.Prime)
    (hPbound : ∀ n p,p∈P n → p≤M n)
    (hA : ∀ n a,a∈A n → (e+1)*M n≤a ∧ a≤N n)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hcard : ∀ᶠ n in atTop,(P n).card≤N n)
    (hlogP : Tendsto (fun n ↦ log ((P n).card:ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop, ∃ P' D : Finset ℕ,
      P'⊆P n ∧ PrimeShiftCovers (e+1) (↑(A n)) (↑P') (↑D) ∧
      ((P'.card:ℝ)+D.card)≤(1+δ)*sparseScale (e+2) (N n) (A n).card ∧
      (D.card:ℝ)≤δ*sparseScale (e+2) (N n) (A n).card := by
  classical
  let X (n : ℕ) := {p // p∈P n}
  let A' (n : ℕ) := {a // a∈A n}
  let Z (n : ℕ) (_ : Fin e) := X n
  let T (n : ℕ) := primeSolvedTable (hprime n) (hPbound n) (hA n)
  have hcardX (n : ℕ) : Fintype.card (X n)=(P n).card := Fintype.card_coe _
  have hcardA (n : ℕ) : Fintype.card (A' n)=(A n).card := Fintype.card_coe _
  have hcardZ (n : ℕ) (i : Fin e) : Fintype.card (Z n i)=(P n).card := hcardX n
  have H := hupper N X A' Z T hN (by
      filter_upwards [hcard] with n hn
      exact ⟨by simpa [hcardX] using hn,fun i ↦ by simpa [hcardZ] using hn⟩)
    (by simpa only [hcardX] using hlogP)
    (fun i ↦ by simpa only [hcardZ] using hlogP)
    (by simpa only [hcardA] using hm)
    (by simpa only [hcardA] using hu)
    (by simpa only [hcardA] using hus)
  intro δ hδ
  filter_upwards [H δ hδ] with n hn
  obtain ⟨R,B,Y,hcov,hcost,hsmall⟩ := hn
  let P' := primeSideUnion R B
  let D := Y.image Fin.val
  have hPcard := primeSideUnion_card_le R B
  have hDcard : D.card≤Y.card := Finset.card_image_le
  refine ⟨P',D,primeSideUnion_subset R B,primeSolvedTable_cover (hprime n) (hPbound n) (hA n) R B Y hcov,?_,?_⟩
  · apply (show ((P'.card:ℝ)+D.card)≤(R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card by
      have hp : (P'.card:ℝ)≤(R.card:ℝ)+∑ i,((B i).card:ℝ) := by exact_mod_cast hPcard
      exact add_le_add hp (by exact_mod_cast hDcard)).trans
    simpa only [hcardA] using hcost
  · apply (show (D.card:ℝ)≤(Y.card:ℝ) by exact_mod_cast hDcard).trans
    apply le_trans _ (by simpa only [hcardA] using hsmall)
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)


/-- Deterministic finite padding, with empty default when the requested
cardinality is infeasible. Never leaves the ambient interval. -/
noncomputable def padWithin (S I : Finset ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact if h : S⊆I ∧ S.card≤m ∧ m≤I.card then
    Classical.choose (Finset.exists_subsuperset_card_eq h.1 h.2.1 h.2.2) else ∅

theorem padWithin_subset (S I : Finset ℕ) (m : ℕ) : padWithin S I m⊆I := by
  classical
  unfold padWithin
  split
  · rename_i h
    exact (Classical.choose_spec (Finset.exists_subsuperset_card_eq h.1 h.2.1 h.2.2)).2.1
  · exact Finset.empty_subset _
  
theorem padWithin_spec {S I : Finset ℕ} {m : ℕ} (h : S⊆I ∧ S.card≤m ∧ m≤I.card) :
    S⊆padWithin S I m ∧ (padWithin S I m).card=m := by
  classical
  unfold padWithin
  rw [dite_eq_left h]
  have hh := Classical.choose_spec (Finset.exists_subsuperset_card_eq h.1 h.2.1 h.2.2)
  exact ⟨hh.1,hh.2.2⟩

/-- Construct the manuscript's prime alphabets at a scaled endpoint.
Using a fixed-fraction subinterval is a harmless stronger restriction. -/
theorem localized_prime_alphabet {d : ℕ} (hd : 0<d) (N T : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hT : Tendsto (fun n ↦ (T n:ℝ)) atTop atTop)
    (hlog : Tendsto (fun n ↦ log (T n:ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hTN : ∀ᶠ n in atTop,T n≤N n) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∃ P : ℕ→Finset ℕ,
      (∀ n p,p∈P n → p.Prime ∧ p≤⌊(T n:ℝ)/(2*d)⌋₊ ∧ c*(T n:ℝ)/(2*d)≤p) ∧
      (∀ᶠ n in atTop,(P n).card≤N n) ∧
      Tendsto (fun n ↦ log ((P n).card:ℝ)/log (N n:ℝ)) atTop (𝓝 1) := by
  obtain ⟨c,hc,hc1,hinterval⟩ := primeInterval_log_scale
  let x (n : ℕ) := (T n:ℝ)/(2*d)
  let P (n : ℕ) := primeInterval (c*x n) (x n)
  have hx0 (n : ℕ) : 0≤x n := by dsimp [x]; positivity
  have hscaled := scaled_endpoint_log (c:=2*(d:ℝ)) (by positivity) hN hT hlog
  have hlogP := hinterval x hscaled.1
  refine ⟨c,hc,hc1,P,?_,?_,?_⟩
  · intro n p hp
    have hh := (primeInterval_mem (mul_nonneg hc.le (hx0 n)) (hx0 n)).mp hp
    refine ⟨hh.1, (Nat.le_floor_iff (hx0 n)).mpr hh.2.2,?_⟩
    have he : c*(T n:ℝ)/(2*d)=c*x n := by dsimp [x]; ring
    exact he.le.trans hh.2.1.le
  · filter_upwards [hTN] with n hn
    have hxd : x n≤(T n:ℝ) := by
      dsimp [x]; apply div_le_self (Nat.cast_nonneg _)
      have hh : (1:ℝ)≤d := by exact_mod_cast hd
      linarith
    have hp := primeInterval_card_le_endpoint (a:=c*x n) (hx0 n)
    have hh : ((⌊x n⌋₊:ℕ):ℝ)≤(N n:ℝ) := (Nat.floor_le (hx0 n)).trans (hxd.trans (by exact_mod_cast hn))
    exact hp.trans (by exact_mod_cast hh)
  · apply (by simpa using hlogP.mul hscaled.2 : Tendsto
      (fun n ↦ log ((P n).card:ℝ)/log (x n)*(log (x n)/log (N n:ℝ))) atTop (𝓝 1)).congr'
    filter_upwards [hscaled.1.eventually_gt_atTop 1] with n hn
    have hx : log (x n) ≠ 0 := (log_pos hn).ne'
    rw [← mul_div_assoc,div_mul_cancel₀ _ hx]

set_option maxHeartbeats 600000 in
/-- Integer prime upper application, conditional only on the actual generic
restricted solved-table upper theorem awaiting its final proof. All
integer-specific estimates, padding, small-target coverage and union
are discharged. -/
theorem prime_application_consumer {e : ℕ} (hupper : SolvedBoxUpper e)
    (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,2*(e+1)≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop, ∃ P D : Finset ℕ,
      (∀ p∈P,p.Prime) ∧ PrimeShiftCovers (e+1) (↑(A n)) (↑P) (↑D) ∧
      ((P.card:ℝ)+D.card)≤(1+δ)*sparseScale (e+2) (N n) (A n).card ∧
      (D.card:ℝ)≤δ*sparseScale (e+2) (N n) (A n).card := by
  classical
  let d := e+1
  let m (n : ℕ) := (A n).card
  let T (n : ℕ) := primeCutoff (e+2) (N n) (m n)
  let B (n : ℕ) := sparseScale (e+2) (N n) (m n)
  have hh : 2≤e+2 := by omega
  have hd : 0<d := by dsimp [d]; omega
  obtain ⟨hT,hlogT,hTsmall⟩ := primeCutoff_log_scale hh N m hN hu hus
  have hmsmall := sparse_m_ratio_zero hh N m hN hm hu hus
  have hTN : ∀ᶠ n in atTop,T n≤N n := by
    filter_upwards [hN.eventually_gt_atTop 0,hTsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn ht
    have hh := ((div_lt_iff₀ hn).mp ht).le
    have h : (T n:ℝ)≤(N n:ℝ) := by simpa [T] using hh
    exact_mod_cast h
  obtain ⟨c,hc,hc1,P,hP,hPcard,hPlog⟩ := localized_prime_alphabet hd N T hN hT hlogT hTN
  let L (n : ℕ) := (A n).filter (fun a ↦ T n<a)
  let I (n : ℕ) := Finset.Ioc (T n) (N n)
  let A' (n : ℕ) := padWithin (L n) (I n) (m n)
  let M (n : ℕ) := ⌊(T n:ℝ)/(2*d)⌋₊
  have hgood : ∀ᶠ n in atTop,L n⊆I n ∧ (L n).card≤m n ∧ m n≤(I n).card := by
    filter_upwards [hA,hN.eventually_gt_atTop 0,
      hTsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hmsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hAn hn ht hm'
    have htR : (T n:ℝ)<(N n:ℝ)/2 := by have hh := (div_lt_iff₀ hn).mp ht; linarith
    have hmR : (m n:ℝ)<(N n:ℝ)/2 := by have hh := (div_lt_iff₀ hn).mp hm'; linarith
    have hsum : T n+m n≤N n := by exact_mod_cast (show (T n:ℝ)+(m n:ℝ)≤N n by linarith)
    refine ⟨?_,Finset.card_filter_le _ _,?_⟩
    · intro a ha
      obtain ⟨haA,haT⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_Ioc.mpr ⟨haT,(hAn a haA).2⟩
    · dsimp [I]; simp; omega
  have hpad : ∀ᶠ n in atTop,L n⊆A' n ∧ (A' n).card=m n :=
    hgood.mono fun _ hn ↦ padWithin_spec hn
  have hAlarge : ∀ n a,a∈A' n → (e+1)*M n≤a ∧ a≤N n := by
    intro n a ha
    have hi := Finset.mem_Ioc.mp (padWithin_subset (L n) (I n) (m n) ha)
    have hm : (d:ℝ)*(M n:ℝ)≤T n := by
      have hh := Nat.floor_le (show 0≤(T n:ℝ)/(2*d) by positivity)
      calc
        _ ≤ (d:ℝ)*((T n:ℝ)/(2*d)) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ _ := by field_simp; linarith
    have hm' : d*M n≤T n := by exact_mod_cast hm
    exact ⟨hm'.trans hi.1.le,hi.2⟩
  have hmA' : ∀ᶠ n in atTop,0<(A' n).card := by filter_upwards [hpad,hm] with n hp hm'; simpa [hp.2,m] using hm'
  have huA' : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A' n).card) atTop atTop :=
    hu.congr' (hpad.mono fun n hp ↦ by simp [hp.2,m])
  have husA' : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A' n).card/log (N n:ℝ)) atTop (𝓝 0) :=
    hus.congr' (hpad.mono fun n hp ↦ by simp [hp.2,m])
  have Hlarge := prime_box_consumer hupper N M P A'
    (fun n p hp ↦ (hP n p hp).1) (fun n p hp ↦ (hP n p hp).2.1)
    hAlarge hN hPcard hPlog hmA' huA' husA'
  obtain ⟨C,hC,Hsmall⟩ := prime_initial_interval hd
  have hRatio := primeCutoff_cost_ratio_zero hh N m hN hm hu hus
  have hcostSmall : Tendsto (fun n ↦ C*(rootScale (e+2) (T n)*log (T n:ℝ)/B n)) atTop (𝓝 0) := by
    simpa [T,B,m,d] using hRatio.const_mul C
  have hTnat : Tendsto T atTop atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [hT.eventually_ge_atTop (b:ℝ)] with n hn
    exact_mod_cast hn
  intro δ hδ
  filter_upwards [Hlarge (δ/2) (by positivity),hpad,hA,hTnat.eventually Hsmall,
    hcostSmall.eventually (gt_mem_nhds (by positivity : (0:ℝ)<δ/2)),
    hN.eventually_gt_atTop 1,hm,hu.eventually_gt_atTop 0] with n hn hp hAn hs hcs hNn hmn hun
  obtain ⟨P₁,D₁,hP₁,hcov₁,hcost₁,hD₁⟩ := hn
  obtain ⟨P₀,D₀,hP₀,hcov₀,hcost₀⟩ := hs
  have hBpos : 0<B n := by
    unfold B sparseScale
    have hhR : 0<((e+2:ℕ):ℝ)^2/((e+2:ℕ)-1:ℕ) := by
      apply div_pos (by positivity)
      exact_mod_cast (show 0<(e+2:ℕ)-1 by omega)
    exact div_pos (mul_pos (mul_pos hhR (by exact_mod_cast hmn)) hun) (log_pos hNn)
  have hsmallCost : (P₀.card:ℝ)+D₀.card≤δ/2*B n := by
    apply hcost₀.trans
    have h := (div_lt_iff₀ hBpos).mp (show C*(rootScale (e+2) (T n)*log (T n:ℝ))/B n<δ/2 by
      dsimp [d] at *; simpa [mul_div_assoc] using hcs)
    nlinarith
  let Q := P₀∪P₁
  let D := D₀∪D₁
  refine ⟨Q,D,?_,?_,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hP₀ p hp
    · exact (hP n p (hP₁ hp)).1
  · intro a ha
    by_cases haT : a≤T n
    · obtain ⟨t,ht,y,hy,hs⟩ := hcov₀ a (Finset.mem_Icc.mpr ⟨(hAn a ha).1,haT⟩)
      exact ⟨t,fun i ↦ Finset.mem_union_left _ (ht i),y,Finset.mem_union_left _ hy,hs⟩
    · have haL : a∈L n := Finset.mem_filter.mpr ⟨ha,lt_of_not_ge haT⟩
      obtain ⟨t,ht,y,hy,hs⟩ := hcov₁ a (hp.1 haL)
      exact ⟨t,fun i ↦ Finset.mem_union_right _ (ht i),y,Finset.mem_union_right _ hy,hs⟩
  · have h1 : ((Q.card:ℝ)≤(P₀.card:ℝ)+P₁.card) := by exact_mod_cast Finset.card_union_le _ _
    have h2 : ((D.card:ℝ)≤(D₀.card:ℝ)+D₁.card) := by exact_mod_cast Finset.card_union_le _ _
    rw [hp.2] at hcost₁
    change _≤(1+δ)*B n
    nlinarith
  · have h2 : ((D.card:ℝ)≤(D₀.card:ℝ)+D₁.card) := by exact_mod_cast Finset.card_union_le _ _
    rw [hp.2] at hD₁
    change _≤δ*B n
    nlinarith [show (0:ℝ)≤(P₀.card:ℝ) from Nat.cast_nonneg _]


set_option maxHeartbeats 600000 in
/-- The finite localized boxes imply the positive thin-basis direction.
Only the generic solved-table upper theorem is an intermediate premise;
the padding, localization and infinite assembly are actual proofs. -/
theorem thin_envelope_sufficient_consumer {e : ℕ} (hupper : SolvedBoxUpper e)
    (f : ℕ→ℝ) (hf : EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n))
    (A : Set ℕ) (hApos : ∀ a∈A,0<a) (hAf : ∀ n,(countUpTo A n:ℝ)≤f n) :
    ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) ∧
      ∃ K : ℕ,∀ a∈A,K<a → ∃ t : Fin (e+1)→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧
        ∃ y∈B,(∑ i,t i)+y=a := by
  classical
  let d := e+1
  let h := e+2
  let T (k : ℕ) : ℕ := 2^k
  let N (k : ℕ) := 2*T k
  let m (k : ℕ) := thinPadding h f (N k)
  let I (k : ℕ) := Finset.Ioc (T k) (N k)
  let S (k : ℕ) := (I k).filter fun a ↦ a∈A
  let A' (k : ℕ) := padWithin (S k) (I k) (m k)
  let M (k : ℕ) := ⌊(T k:ℝ)/(2*d)⌋₊
  have hh : 2≤h := by dsimp [h]; omega
  have hd : 0<d := by dsimp [d]; omega
  have hT : Tendsto (fun k ↦ (T k:ℝ)) atTop atTop := by
    simpa [T] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hN : Tendsto (fun k ↦ (N k:ℝ)) atTop atTop := by
    simpa [N,Nat.cast_mul] using hT.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hNnat : Tendsto N atTop atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [hN.eventually_ge_atTop (b:ℝ)] with n hn
    exact_mod_cast hn
  have hTN : ∀ᶠ k in atTop,T k≤N k := Eventually.of_forall fun k ↦ by dsimp [N];omega
  have hTlog : Tendsto (fun k ↦ log (T k:ℝ)/log (N k:ℝ)) atTop (𝓝 1) := by
    have hL : Tendsto (fun k ↦ log (N k:ℝ)) atTop atTop := tendsto_log_atTop.comp hN
    have hc : Tendsto (fun k ↦ log 2/log (N k:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    apply (by simpa using tendsto_const_nhds.sub hc : Tendsto
      (fun k ↦ 1-log 2/log (N k:ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [hN.eventually_gt_atTop 1,hT.eventually_gt_atTop 0] with k hn ht
    have he : log (N k:ℝ)=log 2+log (T k:ℝ) := by
      dsimp [N]; push_cast; rw [log_mul (by norm_num) ht.ne']
    have hl : 0<log (N k:ℝ) := log_pos hn
    field_simp [hl.ne']
    linarith
  obtain ⟨c,hc,hc1,P,hP,hPcard,hPlog⟩ := localized_prime_alphabet hd N T hN hT hTlog hTN
  have hgood : ∀ᶠ k in atTop,S k⊆I k ∧ (S k).card≤m k ∧ m k≤(I k).card := by
    filter_upwards [hNnat.eventually (thinPadding_half hh f hf)] with k hm
    have hSm : ((S k).card:ℝ)≤(m k:ℝ) := by
      have hsub : S k⊆@Finset.filter ℕ (fun a ↦ a∈A)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 (N k)) := by
        intro a ha
        have hn := Finset.mem_filter.mp ha
        have hh := Finset.mem_Ioc.mp hn.1
        exact (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega,hh.2⟩,hn.2⟩
      have hcount : (S k).card≤countUpTo A (N k) := Finset.card_le_card hsub
      exact (show ((S k).card:ℝ)≤countUpTo A (N k) by exact_mod_cast hcount).trans
        ((hAf _).trans (thinPadding_lower h f (N k)).1)
    refine ⟨Finset.filter_subset _ _,by exact_mod_cast hSm,?_⟩
    have hhalf : (m k:ℝ)≤T k := by dsimp [N,m] at *; push_cast at hm; linarith
    have hcard : (I k).card=T k := by simp [I,N]; omega
    rw [hcard]; exact_mod_cast hhalf
  have hpad : ∀ᶠ k in atTop,S k⊆A' k ∧ (A' k).card=m k := hgood.mono fun _ hk ↦ padWithin_spec hk
  have hA' : ∀ k a,a∈A' k → (e+1)*M k≤a ∧ a≤N k := by
    intro k a ha
    have hi := Finset.mem_Ioc.mp (padWithin_subset (S k) (I k) (m k) ha)
    have hm : (d:ℝ)*(M k:ℝ)≤T k := by
      have hh := Nat.floor_le (show 0≤(T k:ℝ)/(2*d) by positivity)
      calc
        _ ≤ (d:ℝ)*((T k:ℝ)/(2*d)) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ _ := by field_simp; linarith
    have hm' : d*M k≤T k := by exact_mod_cast hm
    exact ⟨hm'.trans hi.1.le,hi.2⟩
  have hmpos : ∀ᶠ k in atTop,0<(A' k).card := by
    filter_upwards [hpad,hN.eventually_ge_atTop 1] with k hp hn
    rw [hp.2]
    have hR : 0<rootScale h (N k) := by unfold rootScale; positivity
    exact_mod_cast hR.trans_le (thinPadding_lower h f (N k)).2
  obtain ⟨hu0,hus0⟩ := thinPadding_regime hh f hf
  have hu : Tendsto (fun k ↦ primeSparseU (e+2) (N k) (A' k).card) atTop atTop :=
    (hu0.comp hNnat).congr' (hpad.mono fun k hp ↦ by simp [hp.2,m,h])
  have hus : Tendsto (fun k ↦ primeSparseU (e+2) (N k) (A' k).card/log (N k:ℝ)) atTop (𝓝 0) :=
    (hus0.comp hNnat).congr' (hpad.mono fun k hp ↦ by simp [hp.2,m,h])
  have H := prime_box_consumer hupper N M P A'
    (fun n p hp ↦ (hP n p hp).1) (fun n p hp ↦ (hP n p hp).2.1)
    hA' hN hPcard hPlog hmpos hu hus 1 one_pos
  have hmfull : ∀ᶠ k in atTop,0<m k := by
    filter_upwards [hpad,hmpos] with k hp hm'; simpa [hp.2] using hm'
  let c' := min (c/(2*d)) (1/2)
  have hc' : 0<c' := lt_min (by positivity) (by norm_num)
  have hlocal : ∀ᶠ k in atTop,∃ P' D : Finset ℕ,
      (∀ p∈P',p.Prime) ∧
      PrimeShiftCovers d (A∩{a | T k<a ∧ a≤N k}) (↑P') (↑D) ∧
      (∀ p∈P'∪D,c'*(T k:ℝ)≤p) ∧
      ((P'.card:ℝ)+D.card)≤2*sparseScale h (N k) (m k) := by
    filter_upwards [H,hpad] with k hk hp
    obtain ⟨P',D,hP',hcov,hcost,hsmall⟩ := hk
    let D' := D.filter fun y : ℕ ↦ (T k:ℝ)/2≤(y:ℝ)
    refine ⟨P',D',fun p hmem ↦ (hP k p (hP' hmem)).1,?_,?_,?_⟩
    · intro a ha
      have haS : a∈S k := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ha.2,ha.1⟩
      obtain ⟨t,ht,y,hy,hs⟩ := hcov a (hp.1 haS)
      have hsum : (∑ i : Fin d,(t i:ℝ))≤(T k:ℝ)/2 := by
        calc
          _ ≤ ∑ _i : Fin d,(M k:ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hh : t i≤M k := (hP k _ (hP' (ht i))).2.1
            exact_mod_cast hh
          _ = (d:ℝ)*(M k:ℝ) := by simp
          _ ≤ _ := by
            have hh := Nat.floor_le (show 0≤(T k:ℝ)/(2*d) by positivity)
            calc
              _ ≤ (d:ℝ)*((T k:ℝ)/(2*d)) := mul_le_mul_of_nonneg_left hh (by positivity)
              _ = _ := by field_simp
      have hs' : (∑ i : Fin d,(t i:ℝ))+(y:ℝ)=a := by exact_mod_cast hs
      have hTa : (T k:ℝ)<a := by exact_mod_cast ha.2.1
      exact ⟨t,ht,y,Finset.mem_filter.mpr ⟨hy,by linarith⟩,hs⟩
    · intro p hp'
      rcases Finset.mem_union.mp hp' with hp' | hp'
      · have hlower := (hP k p (hP' hp')).2.2
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (by
          convert hlower using 1; ring)
      · have hlower := (Finset.mem_filter.mp hp').2
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (by
          convert hlower using 1; ring)
    · have hD' : (D'.card:ℝ)≤D.card := by exact_mod_cast Finset.card_filter_le _ _
      rw [hp.2] at hcost
      change _≤2*sparseScale h (N k) (m k)
      norm_num at hcost
      linarith
  obtain ⟨K,hK⟩ := eventually_atTop.1 hlocal
  let P' (k : ℕ) := if hk : K≤k then Classical.choose (hK k hk) else ∅
  let D (k : ℕ) := if hk : K≤k then Classical.choose (Classical.choose_spec (hK k hk)) else ∅
  have hchosen (k : ℕ) (hk : K≤k) :
      (∀ p∈P' k,p.Prime) ∧
      PrimeShiftCovers d (A∩{a | 2^k<a ∧ a≤2^(k+1)}) (↑(P' k)) (↑(D k)) ∧
      (∀ p∈P' k∪D k,c'*(2:ℝ)^k≤p) ∧
      (((P' k).card:ℝ)+(D k).card)≤2*sparseScale h (N k) (m k) := by
    have hh := Classical.choose_spec (Classical.choose_spec (hK k hk))
    simpa [P',D,hk,T,N,pow_succ,mul_comm] using hh
  have hcost : ∀ η : ℝ,0<η → ∀ᶠ k : ℕ in atTop,
      (((P' k).card:ℝ)+(D k).card)≤η*rootScale h (2^k) := by
    intro η hη
    have hScale0 : Tendsto (fun k ↦ sparseScale h (N k) (m k)/rootScale h (N k)) atTop (𝓝 0) :=
      sparseScale_ratio_zero hh N m hN hmfull (hu0.comp hNnat)
    filter_upwards [hScale0.eventually (gt_mem_nhds (by positivity : (0:ℝ)<η/4)),eventually_ge_atTop K] with k hs hk
    have hNpos : 0<(N k:ℝ) := by positivity
    have hR : 0<rootScale h (N k) := by unfold rootScale; positivity
    have hscale := (div_lt_iff₀ hR).mp hs
    have hRle : rootScale h (N k)≤2*rootScale h (2^k) := by
      have he1 : (h:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤h by omega))
      unfold rootScale N T
      push_cast
      rw [mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num) he1).trans_eq (rpow_one _)) (by positivity)
    have hh := (hchosen k hk).2.2.2
    nlinarith [mul_le_mul_of_nonneg_left hRle (show 0≤η/2 by positivity)]
  obtain ⟨B,hB,hcnt,hprime⟩ := thin_basis_from_local_prime_boxes hd A hApos K P' D hc'
    (fun k hk ↦ (hchosen k hk).1) (fun k hk ↦ (hchosen k hk).2.1)
    (fun k hk ↦ (hchosen k hk).2.2.1) hcost
  exact ⟨B,hB,hcnt,2^K,hprime⟩

end SharpSparseBases
