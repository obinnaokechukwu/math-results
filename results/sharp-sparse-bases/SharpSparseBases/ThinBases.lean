module
public import SharpSparseBases.PrimeBases
public import SharpSparseBases.CountingLower
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! Counting functions and localized infinite unions for the thin-basis
threshold. Zero is allowed as a summand but not counted in B(n). -/
@[expose] public section
open scoped BigOperators
open Filter Real
namespace SharpSparseBases

noncomputable def countUpTo (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun x ↦ x∈S).card

theorem countUpTo_mono {A B : Set ℕ} (h : A⊆B) (n : ℕ) :
    countUpTo A n ≤ countUpTo B n := by
  classical
  unfold countUpTo
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1,h (Finset.mem_filter.mp hx).2⟩

theorem countUpTo_finset_le (B : Finset ℕ) (n : ℕ) : countUpTo (↑B) n ≤ B.card := by
  classical
  unfold countUpTo
  apply Finset.card_le_card
  intro x hx
  exact (@Finset.mem_filter ℕ _ (fun y ↦ Classical.propDecidable (y∈(↑B : Set ℕ))) _ _).mp hx |>.2

theorem countUpTo_mono_n (A : Set ℕ) : Monotone (countUpTo A) := by
  classical
  intro m n h
  unfold countUpTo
  apply Finset.card_le_card
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,(Finset.mem_Icc.mp ha).2.trans h⟩,hb⟩

noncomputable def rootScale (h n : ℕ) : ℝ := (n:ℝ)^((h:ℝ)⁻¹)

def CountLittleO (S : Set ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (countUpTo S n:ℝ) ≤ ε*g n

def EnvelopeLittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, f n ≤ ε*g n

theorem rootScale_tendsto {h : ℕ} (hh : 0<h) :
    Tendsto (rootScale h) atTop atTop := by
  unfold rootScale
  exact (tendsto_rpow_atTop (by positivity : 0<(h:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop

theorem geom_sum_bound_real {q : ℝ} (hq : 1<q) (K : ℕ) :
    ∑ k∈Finset.range K,q^k ≤ q^K/(q-1) := by
  rw [geom_sum_eq hq.ne']
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
  linarith

/-- The actual geometric-series step: initial finite choices plus a union
of finite localized sets, whose individual cost is little-o of q^k. -/
theorem localized_union_littleO (B₀ : Finset ℕ) (B : ℕ → Finset ℕ)
    (g : ℕ → ℝ) (q C : ℝ) (hq : 1<q) (hC : 0<C)
    (hg : Tendsto g atTop atTop)
    (hloc : ∀ k n, (∃ p∈B k,p≤n) → q^k ≤ C*g n)
    (hcost : ∀ η : ℝ, 0<η → ∀ᶠ k : ℕ in atTop,
      ((B k).card:ℝ) ≤ η*q^k) :
    CountLittleO (↑B₀ ∪ ⋃ k : ℕ, (↑(B k) : Set ℕ)) g := by
  classical
  intro ε hε
  let η := ε*(q-1)/(2*q*C)
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.1 (hcost η hη)
  let D := B₀ ∪ (Finset.range K₀).biUnion B
  have hthreshold : ∀ᶠ n : ℕ in atTop, max (1/C) (2*(D.card:ℝ)/ε) ≤ g n :=
    hg.eventually_ge_atTop _
  filter_upwards [hthreshold] with n hn
  have hgn : 0<g n := lt_of_lt_of_le (by positivity : 0<1/C) ((le_max_left _ _).trans hn)
  have hCg : 1≤C*g n := by
    have h := (div_le_iff₀ hC).mp ((le_max_left _ _).trans hn)
    linarith
  have hex : ∃ K : ℕ, C*g n<q^K := (eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (C*g n))).imp
      (fun k hk ↦ hk k le_rfl)
  let K := Nat.find hex
  have hK : C*g n<q^K := Nat.find_spec hex
  have hKpos : 0<K := by
    by_contra! h
    have hk : K=0 := by omega
    rw [hk,pow_zero] at hK
    linarith
  have hKprev : q^(K-1)≤C*g n := by
    by_contra! h
    have hmin : K≤K-1 := Nat.find_min' hex h
    omega
  have hKbound : q^K≤q*C*g n := by
    have he : K=K-1+1 := by omega
    rw [he,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hKprev (by linarith : 0≤q)]
  let active := (Finset.range K).filter fun k ↦ K₀≤k
  have hsub : (@Finset.filter ℕ (fun x ↦ x∈(↑B₀ ∪ ⋃ k : ℕ,(↑(B k):Set ℕ)))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 n)) ⊆
      D ∪ active.biUnion B := by
    intro p hp
    obtain ⟨hpI,hpS⟩ := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hp
    rcases hpS with hp0 | hpU
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp0)
    · obtain ⟨k,hpB⟩ := Set.mem_iUnion.mp hpU
      by_cases hk : k<K₀
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,hpB⟩))
      · have hpow := hloc k n ⟨p,hpB,(Finset.mem_Icc.mp hpI).2⟩
        have hkK : k<K := by
          by_contra! hge
          have hpw : q^K≤q^k := pow_le_pow_right₀ hq.le hge
          linarith
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK,le_of_not_gt hk⟩,hpB⟩)
  have hcount : (countUpTo (↑B₀ ∪ ⋃ k : ℕ, (↑(B k):Set ℕ)) n:ℝ) ≤
      D.card+∑ k∈active,((B k).card:ℝ) := by
    unfold countUpTo
    rw [← Nat.cast_sum,← Nat.cast_add,Nat.cast_le]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have htail : (∑ k∈active,((B k).card:ℝ))≤ η*(q^K/(q-1)) := calc
    _ ≤ ∑ k∈active,η*q^k := Finset.sum_le_sum fun k hk ↦ hK₀ k (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k∈Finset.range K,η*q^k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = η*(∑ k∈Finset.range K,q^k) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_bound_real hq K) hη.le
  have htail' : η*(q^K/(q-1))≤ ε*g n/2 := by
    calc
      _ ≤ η*((q*C*g n)/(q-1)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hKbound (sub_nonneg.mpr hq.le)) hη.le
      _ = _ := by dsimp [η]; field_simp
  have hD : (D.card:ℝ) ≤ ε*g n/2 := by
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hn)
    nlinarith
  linarith

/-- Specialize localization to dyadic blocks and n^{1/h}. -/
theorem dyadic_union_littleO {h : ℕ} (hh : 0<h) (B₀ : Finset ℕ)
    (B : ℕ→Finset ℕ) {c : ℝ} (hc : 0<c)
    (hloc : ∀ k p, p∈B k → c*(2:ℝ)^k≤p)
    (hcost : ∀ η : ℝ, 0<η → ∀ᶠ k : ℕ in atTop,
      ((B k).card:ℝ)≤η*rootScale h (2^k)) :
    CountLittleO (↑B₀ ∪ ⋃ k : ℕ,(↑(B k):Set ℕ)) (rootScale h) := by
  let q : ℝ := (2:ℝ)^((h:ℝ)⁻¹)
  let C : ℝ := (c^((h:ℝ)⁻¹))⁻¹
  have hpow : 0<(h:ℝ)⁻¹ := by positivity
  have hq : 1<q := Real.one_lt_rpow (by norm_num) hpow
  have hC : 0<C := by dsimp [C]; positivity
  have hscale (k : ℕ) : rootScale h (2^k)=q^k := by
    simp only [rootScale,Nat.cast_pow,Nat.cast_ofNat,q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  apply localized_union_littleO B₀ B (rootScale h) q C hq hC (rootScale_tendsto hh)
  · intro k n
    rintro ⟨p,hp,hpn⟩
    have hl := hloc k p hp
    have hn : c*(2:ℝ)^k ≤ n := hl.trans (by exact_mod_cast hpn)
    have hR := Real.rpow_le_rpow (by positivity : 0≤c*(2:ℝ)^k) hn hpow.le
    rw [Real.mul_rpow hc.le (by positivity)] at hR
    have he : ((2:ℝ)^k)^((h:ℝ)⁻¹)=q^k := by simpa [rootScale] using hscale k
    rw [he] at hR
    dsimp [C,rootScale]
    rwa [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  · intro η hη
    filter_upwards [hcost η hη] with k hk
    simpa only [hscale] using hk


/-- Actual outputs in the disjoint integer block (N,2N], encoded by Fin N. -/
noncomputable def blockOutputs (h N : ℕ) (B : Finset (Fin (2*N+1))) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun a ↦ ∃ t : Fin h → Fin (2*N+1),
    (∀ i,t i∈B) ∧ (∑ i,(t i).val)=N+1+a.val

theorem blockOutputs_card_le (h N : ℕ) (B : Finset (Fin (2*N+1))) :
    (blockOutputs h N B).card ≤ B.card^h := by
  classical
  let T := boxTuples (h:=h) (fun _ ↦ B)
  have he : ∀ a ∈ blockOutputs h N B, ∃ t∈T,(∑ i : Fin h,(t i).val)=N+1+a.val := by
    intro a ha
    unfold blockOutputs at ha
    obtain ⟨t,ht,hs⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨t,mem_boxTuples _ _ |>.mpr ht,hs⟩
  let f (a : Fin N) := if ha : a∈blockOutputs h N B then Classical.choose (he a ha) else fun _ ↦ 0
  have hf (a : Fin N) (ha : a∈blockOutputs h N B) :
      f a∈T ∧ (∑ i : Fin h,(f a i).val)=N+1+a.val := by
    simpa [f,ha] using Classical.choose_spec (he a ha)
  have hc := Finset.card_le_card_of_injOn f (fun a ha ↦ (hf a ha).1) (by
    intro a ha b hb hab
    apply Fin.ext
    have hsum := congrArg (fun t : Fin h → Fin (2*N+1) ↦ ∑ i,(t i).val) hab
    rw [(hf a ha).2,(hf b hb).2] at hsum
    omega)
  exact hc.trans (by simp only [T,card_boxTuples]; simp)

/-- Bad target block obtained from the actual uniform-subset union bound.
The bound used by the paper includes an unnecessary (q+1) prefactor;
we allow that larger bound. -/
theorem exists_bad_block {h N m q : ℕ} (hN : 0<N) (hm : m≤N) (hq : q≤2*N+1)
    (hsmall : ((q+1:ℕ):ℝ)*(Real.exp 1*((2*N+1:ℕ):ℝ)/q)^q*
      (((q:ℝ)^h)/N)^m < 1) :
    ∃ S : Finset (Fin N), S.card=m ∧ ∀ B : Finset (Fin (2*N+1)),
      B.card≤q → ¬ S⊆blockOutputs h N B := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let L := smallLists (Fin (2*N+1)) q
  have hu := uniformProbability_union_le L (blockOutputs h N)
    (by simpa using hm : m≤Fintype.card (Fin N))
    (by positivity : 0≤(q:ℝ)^h) (by
      intro B hB
      have hc := blockOutputs_card_le h N B
      exact_mod_cast hc.trans (Nat.pow_le_pow_left (mem_smallLists.mp hB) _))
  have hL := card_smallLists_le_exp (Fin (2*N+1)) (by simpa using hq)
  have hprob : uniformProbability (Fin N) m (fun S ↦ ∃ B∈L,S⊆blockOutputs h N B)<1 := by
    apply lt_of_le_of_lt hu
    simp only [Fintype.card_fin, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at *
    have hp : 0≤(((q:ℝ)^h)/N)^m := by positivity
    have hcoeff : (L.card:ℝ)≤(q+1)*(Real.exp 1*(2*N+1)/q)^q := by
      apply hL.trans
      nlinarith [mul_nonneg (Nat.cast_nonneg q : 0≤(q:ℝ))
        (show 0≤(Real.exp 1*(2*(N:ℝ)+1)/q)^q by positivity)]
    exact (mul_le_mul_of_nonneg_right hcoeff hp).trans_lt hsmall
  by_contra! hn
  have hall : ∀ S∈mSubsets (Fin N) m, ∃ B∈L,S⊆blockOutputs h N B := by
    intro S hS
    obtain ⟨B,hBc,hcov⟩ := hn S (mem_mSubsets.mp hS)
    exact ⟨B,mem_smallLists.mpr hBc,hcov⟩
  have he : @Finset.filter (Finset (Fin N)) (fun S ↦ ∃ B∈L,S⊆blockOutputs h N B)
      (fun _ ↦ Classical.propDecidable _) (mSubsets (Fin N) m) = mSubsets (Fin N) m :=
    by
      ext S
      rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
      exact ⟨And.left,fun hs ↦ ⟨hs,hall S hs⟩⟩
  rw [uniformProbability,he] at hprob
  have hp : 0<((mSubsets (Fin N) m).card:ℝ) := by
    rw [card_mSubsets,Fintype.card_fin]; exact_mod_cast Nat.choose_pos hm
  rw [div_self hp.ne'] at hprob
  exact (lt_irrefl (1:ℝ)) hprob

/-- Truncate an arbitrary nonnegative integer set at 2N; the extra entry
at zero is the only difference from the paper's counting function. -/
noncomputable def truncatedNatList (B : Set ℕ) (N : ℕ) : Finset (Fin (2*N+1)) := by
  classical
  exact Finset.univ.filter (fun p ↦ p.val∈B)

theorem truncatedNatList_card (B : Set ℕ) (N : ℕ) :
    (truncatedNatList B N).card ≤ countUpTo B (2*N)+1 := by
  classical
  unfold countUpTo
  let D := (Finset.Icc 1 (2*N)).filter fun p ↦ p∈B
  have hc := Finset.card_le_card_of_injOn (fun p : Fin (2*N+1) ↦ p.val)
    (s:=truncatedNatList B N) (t:=insert 0 D) (by
      intro p hp
      by_cases hp0 : p.val=0
      · simp [hp0]
      · apply Finset.mem_insert_of_mem
        change p.val∈D
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,(Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
  exact hc.trans (Finset.card_insert_le _ _)

def blockTargets (N : ℕ) (S : Finset (Fin N)) : Finset ℕ :=
  S.image fun a ↦ N+1+a.val

theorem blockTargets_card (N : ℕ) (S : Finset (Fin N)) :
    (blockTargets N S).card=S.card := by
  apply Finset.card_image_of_injective
  intro a b h
  change N+1+a.val=N+1+b.val at h
  apply Fin.ext
  omega

theorem blockTargets_mem {N : ℕ} {S : Finset (Fin N)} {p : ℕ}
    (hp : p∈blockTargets N S) : N<p ∧ p≤2*N := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  omega

theorem blockTargets_bad {h N q : ℕ} {S : Finset (Fin N)}
    (hbad : ∀ B : Finset (Fin (2*N+1)), B.card≤q → ¬ S⊆blockOutputs h N B)
    (B : Set ℕ) (hcov : NatBasisCovers h (↑(blockTargets N S)) B) :
    q < countUpTo B (2*N)+1 := by
  classical
  by_contra! hq
  apply hbad (truncatedNatList B N) ((truncatedNatList_card B N).trans hq)
  intro a ha
  obtain ⟨t,ht,hs⟩ := hcov (N+1+a.val) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have hle (i : Fin h) : t i≤2*N := by
    have h := Finset.single_le_sum (f:=t) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    rw [hs] at h
    omega
  let t' (i : Fin h) : Fin (2*N+1) := ⟨t i,by have := hle i; omega⟩
  unfold blockOutputs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t',
    fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht i⟩,hs⟩


/-- A finite genuinely hard block with its original target labels. -/
structure BadEnvelopeBlock (h : ℕ) where
  N : ℕ
  S : Finset (Fin N)
  q : ℕ
  bad : ∀ B : Finset (Fin (2*N+1)), B.card≤q → ¬ S⊆blockOutputs h N B

/-- Assemble arbitrarily late hard blocks into a single all-scale envelope
counterexample. The quantitative finite-count input is supplied separately. -/
theorem bad_blocks_envelope {h : ℕ} (hh : 0<h) (f : ℕ→ℝ)
    (hf : Monotone f) (hf0 : ∀ n,0≤f n) {c : ℝ} (hc : 0<c)
    (hblocks : ∀ n m : ℕ, ∃ b : BadEnvelopeBlock h,
      n<b.N ∧ (m:ℝ)+b.S.card≤f b.N ∧ c*rootScale h (2*b.N)≤(b.q:ℝ)) :
    ∃ A : Set ℕ, (∀ a∈A,0<a) ∧ (∀ n,(countUpTo A n:ℝ)≤f n) ∧
      ∀ B : Set ℕ, NatBasisCovers h A B → ¬CountLittleO B (rootScale h) := by
  classical
  let chooseBlock (s : Finset ℕ × ℕ) := Classical.choose (hblocks (2*s.2) s.1.card)
  have hchoose (s : Finset ℕ × ℕ) :
      2*s.2<(chooseBlock s).N ∧ (s.1.card:ℝ)+(chooseBlock s).S.card≤f (chooseBlock s).N ∧
        c*rootScale h (2*(chooseBlock s).N)≤((chooseBlock s).q:ℝ) := Classical.choose_spec (hblocks (2*s.2) s.1.card)
  let run : ℕ → (Finset ℕ × ℕ) := Nat.rec (∅,0) fun _ s ↦
    (s.1∪blockTargets (chooseBlock s).N (chooseBlock s).S,(chooseBlock s).N)
  let b (k : ℕ) := chooseBlock (run k)
  let N (k : ℕ) := (b k).N
  let T (k : ℕ) := blockTargets (N k) (b k).S
  have hrun (k : ℕ) : run (k+1)=((run k).1∪T k,N k) := rfl
  have hNstep (k : ℕ) : N k<N (k+1) := by
    have hp := (hchoose (run (k+1))).1
    rw [hrun] at hp
    change 2*N k<N (k+1) at hp
    omega
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ hNstep
  have hNlower (k : ℕ) : k≤N k := by
    induction k with
    | zero => omega
    | succ k ih => have := hNstep k; omega
  have hprefixMono : Monotone fun k ↦ (run k).1 := by
    apply monotone_nat_of_le_succ
    intro k
    rw [hrun]
    exact Finset.subset_union_left
  have hTin (j k : ℕ) (hj : j<k) : T j⊆(run k).1 := by
    have hh : T j⊆(run (j+1)).1 := by rw [hrun]; exact Finset.subset_union_right
    exact hh.trans (hprefixMono (show j+1≤k by omega))
  have hprefix (k : ℕ) : (((run (k+1)).1).card:ℝ)≤f (N k) := by
    rw [hrun]
    have hcard := Finset.card_union_le (run k).1 (T k)
    have hh := (hchoose (run k)).2.1
    change ((run k).1.card:ℝ)+(b k).S.card≤f (N k) at hh
    have hT : (T k).card=(b k).S.card := blockTargets_card _ _
    exact (show (((run k).1∪T k).card:ℝ)≤((run k).1.card:ℝ)+(b k).S.card by exact_mod_cast hcard.trans (by rw [hT])).trans hh
  let A : Set ℕ := ⋃ k : ℕ, (↑(T k):Set ℕ)
  have hApos : ∀ a∈A,0<a := by
    intro a ha
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
    have := (blockTargets_mem hk).1
    omega
  refine ⟨A,hApos,?_,?_⟩
  · intro n
    have hex : ∃ k, n≤N k := ⟨n,hNlower n⟩
    let k := Nat.find hex
    have hk : n≤N k := Nat.find_spec hex
    have hAcount : countUpTo A n≤((run k).1).card := by
      unfold countUpTo
      apply Finset.card_le_card
      intro a ha
      obtain ⟨haI,haA⟩ := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ha
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp haA
      have hjk : j<k := by
        by_contra! hge
        have hNle := hNmono.monotone hge
        have hlt := (blockTargets_mem hj).1
        have hn := (Finset.mem_Icc.mp haI).2
        omega
      exact hTin j k hjk hj
    by_cases hk0 : k=0
    · have hzero : (run k).1.card=0 := by rw [hk0];rfl
      rw [hzero] at hAcount
      have hcount : countUpTo A n=0 := by omega
      simpa [hcount] using hf0 n
    · obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hlt : N l<n := by
        by_contra! hle
        have hmin := Nat.find_min' hex hle
        change k≤l at hmin
        omega
      apply (show (countUpTo A n:ℝ)≤((run k).1.card:ℝ) by exact_mod_cast hAcount).trans
      rw [hl]
      exact (hprefix l).trans (hf hlt.le)
  · intro B hcov hthin
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (hthin (c/2) (by positivity))
    have hscale : ∀ᶠ n : ℕ in atTop, 2/c<rootScale h n :=
      (rootScale_tendsto hh).eventually_gt_atTop _
    obtain ⟨n₁,hn₁⟩ := eventually_atTop.1 hscale
    let k := max n₀ n₁
    have hnk : k≤N k := hNlower k
    have h0 : n₀≤2*N k := by have hh : n₀≤k := le_max_left n₀ n₁; omega
    have h1 : n₁≤2*N k := by have hh : n₁≤k := le_max_right n₀ n₁; omega
    have hcovk : NatBasisCovers h (↑(T k)) B := by
      intro a ha
      exact hcov a (Set.mem_iUnion.mpr ⟨k,ha⟩)
    have hbad := blockTargets_bad (b k).bad B hcovk
    have hbad' : ((b k).q:ℝ)<(countUpTo B (2*N k):ℝ)+1 := by exact_mod_cast hbad
    have hq := (hchoose (run k)).2.2
    change c*rootScale h (2*N k)≤((b k).q:ℝ) at hq
    have hthin' := hn₀ (2*N k) h0
    have hg := (div_lt_iff₀ hc).mp (hn₁ (2*N k) h1)
    nlinarith


set_option maxHeartbeats 1000000 in
/-- At threshold m=α N^{1/h}log N a sufficiently small fixed fraction
of N^{1/h} basis entries cannot cover some m-set in the next block.
We use a slightly coarser but sufficient logarithmic estimate. -/
theorem threshold_bad_blocks {h : ℕ} (hh : 2≤h) {α : ℝ} (hα : 0<α) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      ∃ b : BadEnvelopeBlock h, b.N=N ∧
        (b.S.card:ℝ)≤α*rootScale h N*log N ∧
        c*rootScale h (2*N)≤b.q := by
  have hh0 : 0<h := by omega
  let K : ℝ := 10/α+1
  let γ : ℝ := exp (-K)
  have hK : 0<K := by dsimp [K]; positivity
  have hγ : 0<γ := exp_pos _
  have hγ1 : γ<1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨γ/4,by positivity,?_⟩
  have he : 0<(h:ℝ)⁻¹ := by positivity
  have he1 : (h:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<h by omega))
  have hg := rootScale_tendsto hh0
  have ht : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : ∀ᶠ N : ℕ in atTop, log (N:ℝ)≤(α⁻¹)*(N:ℝ)^(1-(h:ℝ)⁻¹) := by
    have ho := (isLittleO_log_rpow_atTop (sub_pos.mpr he1)).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [ho.def (by positivity : 0<α⁻¹),eventually_ge_atTop (1:ℕ)] with N hn hN
    change ‖log (N:ℝ)‖ ≤ α⁻¹*‖(N:ℝ)^(1-(h:ℝ)⁻¹)‖ at hn
    have hN' : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
    have hlogN : 0≤log (N:ℝ) := log_nonneg hN'
    have hpowN : 0≤(N:ℝ)^(1-(h:ℝ)⁻¹) := rpow_nonneg (by positivity) _
    simpa only [Real.norm_of_nonneg hlogN, Real.norm_of_nonneg hpowN] using hn
  filter_upwards [hg.eventually_ge_atTop (max 1 (max (2/γ) (2/α))),
    ht.eventually_ge_atTop 1, hL,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 2 (4*exp 1))] with N hR hlog hsmall hN
  let X := rootScale h N
  let L := log (N:ℝ)
  let m := ⌊α*X*L⌋₊
  let q := ⌊γ*X⌋₊
  have hX : 1≤X := (le_max_left _ _).trans hR
  have hX0 : 0<X := by linarith
  have hXg : 2/γ≤X := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hXa : 2/α≤X := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hN2 : (2:ℝ)≤N := (le_max_left _ _).trans hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hL0 : 0<L := by linarith
  have hγX : 2≤γ*X := by have := (div_le_iff₀ hγ).mp hXg; nlinarith
  have hαX : 2≤α*X := by have := (div_le_iff₀ hα).mp hXa; nlinarith
  have hαXL : 2≤α*X*L := by nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤α*X by positivity)]
  have hqlo : γ*X/2≤(q:ℝ) := by
    have h := Nat.lt_floor_add_one (γ*X)
    dsimp [q]; linarith
  have hqhi : (q:ℝ)≤γ*X := Nat.floor_le (by positivity)
  have hmlo : α*X*L/2≤(m:ℝ) := by
    have h := Nat.lt_floor_add_one (α*X*L)
    dsimp [m]; linarith
  have hmhi : (m:ℝ)≤α*X*L := Nat.floor_le (by positivity)
  have hqpos : (1:ℝ)≤q := by linarith
  have hXN : X≤(N:ℝ) := by
    dsimp [X,rootScale]
    exact (rpow_le_rpow_of_exponent_le (by linarith) he1.le).trans_eq (rpow_one _)
  have hqN : (q:ℝ)≤N := hqhi.trans ((mul_le_of_le_one_left hX0.le hγ1.le).trans hXN)
  have hmN : (m:ℝ)≤N := by
    apply hmhi.trans
    calc
      _ ≤ α*X*(α⁻¹*(N:ℝ)^(1-(h:ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = X*(N:ℝ)^(1-(h:ℝ)⁻¹) := by field_simp
      _ = N := by dsimp [X,rootScale]; rw [← rpow_add hN0]; ring_nf; exact rpow_one _
  have hXpow : X^h=(N:ℝ) := by
    dsimp [X,rootScale]
    rw [← rpow_natCast,← rpow_mul hN0.le,inv_mul_cancel₀ (by positivity : (h:ℝ)≠0),rpow_one]
  have hvisible : (q:ℝ)^h/N≤γ^h := by
    apply (div_le_iff₀ hN0).mpr
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg q) hqhi h
    rw [mul_pow,hXpow] at hp
    exact hp
  have hbase : exp 1*((2*N+1:ℕ):ℝ)/q ≤ (N:ℝ)^2 := by
    have hNexp : 4*exp 1≤(N:ℝ) := (le_max_right _ _).trans hN
    push_cast
    apply (div_le_iff₀ (by linarith : 0<(q:ℝ))).mpr
    have h1 : exp 1*(2*(N:ℝ)+1)≤exp 1*(4*N) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith
    have h2 : exp 1*(4*(N:ℝ))≤(N:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hNexp hN0.le]
    have h3 : (N:ℝ)^2≤(N:ℝ)^2*q := by
      nlinarith [mul_le_mul_of_nonneg_left hqpos (sq_nonneg (N:ℝ))]
    exact h1.trans (h2.trans h3)
  have hqadd : ((q+1:ℕ):ℝ)≤(N:ℝ)^2 := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hN2) hN0.le]
  have hbound : ((q+1:ℕ):ℝ)*(exp 1*((2*N+1:ℕ):ℝ)/q)^q*
      (((q:ℝ)^h)/N)^m < 1 := by
    have hA : ((q+1:ℕ):ℝ)*(exp 1*((2*N+1:ℕ):ℝ)/q)^q ≤
        (N:ℝ)^2*((N:ℝ)^2)^q :=
      mul_le_mul hqadd (pow_le_pow_left₀ (by positivity) hbase q) (by positivity) (by positivity)
    have hB := pow_le_pow_left₀ (by positivity : 0≤(q:ℝ)^h/N) hvisible m
    apply (mul_le_mul hA hB (by positivity) (by positivity)).trans_lt
    have hC : (N:ℝ)^2*((N:ℝ)^2)^q*(γ^h)^m =
        exp (2*L+2*(q:ℝ)*L-K*h*m) := by
      have hNexp : (N:ℝ)=exp L := (exp_log hN0).symm
      rw [hNexp]
      dsimp [γ]
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul]
      rw [← exp_add,← exp_add]
      congr 1
      push_cast
      ring
    rw [hC,exp_lt_one_iff]
    have hqX : (q:ℝ)≤X := hqhi.trans (mul_le_of_le_one_left hX0.le hγ1.le)
    have hKα : K*α=10+α := by dsimp [K]; field_simp
    have h1 : (2:ℝ)*L+2*(q:ℝ)*L≤4*X*L := by
      nlinarith [mul_le_mul_of_nonneg_right hX hL0.le,
        mul_le_mul_of_nonneg_right hqX hL0.le]
    have h2 : 5*X*L≤K*(h:ℝ)*(m:ℝ) := by
      have hhR : (2:ℝ)≤h := by exact_mod_cast hh
      have hmul := mul_le_mul_of_nonneg_left hmlo (show 0≤K*(h:ℝ) by positivity)
      have hcoef : 5≤(K*α)*(h:ℝ)/2 := by rw [hKα]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcoef (show 0≤X*L by positivity)]
    nlinarith [mul_pos hX0 hL0]
  obtain ⟨S,hS,hbad⟩ := exists_bad_block (h:=h) (by exact_mod_cast hN0)
    (by exact_mod_cast hmN : m≤N) (by exact_mod_cast (show (q:ℝ)≤(2*N+1:ℕ) by push_cast; linarith)) hbound
  let b : BadEnvelopeBlock h := ⟨N,S,q,hbad⟩
  refine ⟨b,rfl,?_,?_⟩
  · change (S.card:ℝ)≤α*X*L
    rw [hS]; exact hmhi
  · change γ/4*rootScale h (2*N)≤(q:ℝ)
    have hscale : rootScale h (2*N)≤2*X := by
      simp only [rootScale,Nat.cast_mul,Nat.cast_ofNat,X]
      rw [mul_rpow (by norm_num) hN0.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (rpow_le_rpow_of_exponent_le (by norm_num) he1.le).trans_eq (rpow_one _)
    nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0≤γ/4)]

/-- Necessity direction of the manuscript's infinite thin-basis theorem.
No assumption of a hard-block sequence remains. -/
theorem thin_envelope_necessary {h : ℕ} (hh : 2≤h) (f : ℕ→ℝ)
    (hf : Monotone f) (hf0 : ∀ n,0≤f n)
    (hthin : ∀ A : Set ℕ, (∀ a∈A,0<a) → (∀ n,(countUpTo A n:ℝ)≤f n) →
      ∃ B : Set ℕ, NatBasisCovers h A B ∧ CountLittleO B (rootScale h)) :
    EnvelopeLittleO f (fun n ↦ rootScale h n*log n) := by
  classical
  unfold EnvelopeLittleO
  by_contra! hn
  obtain ⟨ε,hε,hn⟩ := hn
  let α := ε/2
  have hα : 0<α := by positivity
  obtain ⟨c,hc,hblocks⟩ := threshold_bad_blocks hh hα
  have hh0 : 0<h := by omega
  have hneg : ∀ᶠ N : ℕ in atTop, ∃ b : BadEnvelopeBlock h, b.N=N ∧
      (b.S.card:ℝ)≤α*rootScale h N*log N ∧ c*rootScale h (2*N)≤b.q := hblocks
  have hx : ∀ n m : ℕ, ∃ b : BadEnvelopeBlock h,
      n<b.N ∧ (m:ℝ)+b.S.card≤f b.N ∧ c*rootScale h (2*b.N)≤(b.q:ℝ) := by
    intro n m
    have hcost : ∀ᶠ N : ℕ in atTop, (m:ℝ)≤α*rootScale h N*log N := by
      have ht := rootScale_tendsto hh0
      have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually_ge_atTop (m/α),hl.eventually_ge_atTop 1] with N h1 h2
      change 1≤log (N:ℝ) at h2
      have h3 := (div_le_iff₀ hα).mp h1
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤α*rootScale h N by unfold rootScale; positivity)]
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hneg.and hcost)
    have hn' := not_eventually.1 hn
    obtain ⟨N,hN,hbad⟩ := frequently_atTop.1 hn' (max (n+1) M)
    have hNM := (le_max_right _ _).trans hN
    obtain ⟨⟨b,hb,hq,hc'⟩,hm⟩ := hM N hNM
    refine ⟨b,?_,?_,?_⟩
    · rw [hb]; have := (le_max_left (n+1) M).trans hN; omega
    · rw [congrArg f hb]
      have hb' := not_not.mp hbad
      dsimp [α] at hq hm
      nlinarith
    · simpa [hb] using hc'
  obtain ⟨A,hA,hAf,hcontra⟩ := bad_blocks_envelope hh0 f hf hf0 hc hx
  obtain ⟨B,hB,hl⟩ := hthin A hA hAf
  exact (hcontra B hB) hl


/-- Every integer a>1 belongs to exactly one of the usual dyadic
half-open blocks; existence is enough for the assembly. -/
theorem exists_dyadic_block {a : ℕ} (ha : 1<a) :
    ∃ k : ℕ, 2^k<a ∧ a≤2^(k+1) := by
  have hex : ∃ j : ℕ, a≤2^j := ⟨a,a.lt_two_pow_self.le⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hj0 : j≠0 := by
    intro he
    change a≤2^j at hj
    rw [he,pow_zero] at hj
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨k,?_,?_⟩
  · by_contra! h
    have hm := Nat.find_min' hex h
    change j≤k at hm
    omega
  · simpa [j,hk] using hj

/-- The positive direction's exact infinite assembly. The supplied finite
local covers are the conclusions of the restricted prime solved-table theorem;
the current lemma proves localization, counts, and the eventual prime summands. -/
theorem thin_basis_from_local_prime_boxes {d : ℕ} (hd : 0<d) (A : Set ℕ)
    (_ha : ∀ a∈A,0<a) (K : ℕ) (P D : ℕ→Finset ℕ) {c : ℝ} (hc : 0<c)
    (hprime : ∀ k≥K,∀ p∈P k,p.Prime)
    (hcover : ∀ k≥K,PrimeShiftCovers d
      (A ∩ {a | 2^k<a ∧ a≤2^(k+1)}) (↑(P k)) (↑(D k)))
    (hloc : ∀ k≥K,∀ p∈P k∪D k,c*(2:ℝ)^k≤p)
    (hcost : ∀ η : ℝ,0<η → ∀ᶠ k : ℕ in atTop,
      ((P k).card:ℝ)+(D k).card≤η*rootScale (d+1) (2^k)) :
    ∃ B : Set ℕ, NatBasisCovers (d+1) A B ∧ CountLittleO B (rootScale (d+1)) ∧
      ∀ a∈A,2^K<a → ∃ t : Fin d→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧
        ∃ y∈B,(∑ i,t i)+y=a := by
  classical
  let B₀ := Finset.range (2^K+1)
  let C (k : ℕ) := if K≤k then P k∪D k else ∅
  let B : Set ℕ := ↑B₀∪⋃ k : ℕ,(↑(C k):Set ℕ)
  have hCcost : ∀ η : ℝ,0<η → ∀ᶠ k : ℕ in atTop,
      ((C k).card:ℝ) ≤ η*rootScale (d+1) (2^k) := by
    intro η hη
    filter_upwards [hcost η hη,eventually_ge_atTop K] with k hk hkk
    rw [show C k=P k∪D k by simp [C,hkk]]
    exact (show ((P k∪D k).card:ℝ)≤((P k).card:ℝ)+(D k).card by exact_mod_cast Finset.card_union_le _ _).trans hk
  have hCloc (k p : ℕ) (hp : p∈C k) : c*(2:ℝ)^k≤p := by
    by_cases hk : K≤k
    · exact hloc k hk p (by simpa [C,hk] using hp)
    · simp [C,hk] at hp
  have hthin : CountLittleO B (rootScale (d+1)) :=
    dyadic_union_littleO (by omega) B₀ C hc hCloc hCcost
  have hlarge (a : ℕ) (hA : a∈A) (hbig : 2^K<a) :
      ∃ t : Fin d→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧
        ∃ y∈B,(∑ i,t i)+y=a := by
    have h2K : 1≤2^K := Nat.one_le_two_pow
    obtain ⟨k,hka,hak⟩ := exists_dyadic_block (h2K.trans_lt hbig)
    have hk : K≤k := by
      by_contra! h
      have hh : 2^(k+1)≤2^K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨t,ht,y,hy,hs⟩ := hcover k hk a ⟨hA,hka,hak⟩
    have hsub : ↑(P k∪D k)⊆B := by
      intro p hp
      apply Set.mem_union_right
      apply Set.mem_iUnion.mpr
      exact ⟨k,by simpa [C,hk] using hp⟩
    refine ⟨t,fun i ↦ ⟨hprime k hk _ (ht i),hsub (Finset.mem_union_left _ (ht i))⟩,
      y,hsub (Finset.mem_union_right _ hy),hs⟩
  refine ⟨B,?_,hthin,hlarge⟩
  intro a hA
  by_cases hbig : 2^K<a
  · obtain ⟨t,ht,y,hy,hs⟩ := hlarge a hA hbig
    refine ⟨Fin.snoc t y,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hy
      · simpa using (ht j).2
    · simpa [Fin.sum_univ_castSucc] using hs
  · let t : Fin (d+1)→ℕ := fun i ↦ if i=0 then a else 0
    refine ⟨t,?_,?_⟩
    · intro i
      apply Set.mem_union_left
      by_cases hi : i=0
      · simp [t,B₀,hi]; omega
      · simp [t,B₀,hi]
    · simp [t]

end SharpSparseBases
