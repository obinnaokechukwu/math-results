module
public import SharpSparseBases.WeightedMarked
public import SharpSparseBases.WitnessGreedy
public import Mathlib.Data.Finset.Prod

/-! # Exact pair-penalized marked score and greedy coverage
Each row-column cell carries its complete retained set of marks.
Successful witnesses count positions, while the pair penalty counts
unordered conflicting slot pairs once, regardless of mark multiplicity. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedGreedy
open WeightedMarked

variable {Row C : Type*} [Fintype Row] [DecidableEq Row] [Fintype C] [DecidableEq C]

def markColumns {N : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C) (c : C) :
    Finset (Fin N) := I.filter (fun y=>c∈marks y)

def slotPairs {b : ℕ} (D : Finset (Fin b)) : Finset (Fin b×Fin b) :=
  (D×ˢD).filter (fun p=>p.1<p.2)

theorem slotPairs_card {b : ℕ} (D : Finset (Fin b)) :
    (slotPairs D).card=D.card.choose 2 := Finset.card_product_filter_lt

def badPairs {N b : ℕ} (marks : Fin N→Finset C) (Y : Sample N b)
    (D : Finset (Fin b)) : Finset (Fin b×Fin b) :=
  (slotPairs D).filter (fun p=>¬Disjoint (marks (Y p.1)) (marks (Y p.2)))

def rowCover {N b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (Y : Sample N b) : Finset C :=
  (Finset.univ.filter (fun i=>Y i∈I)).biUnion (fun i=>marks (Y i))

noncomputable def Jprime {N b : ℕ} (g k : ℕ) (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) : ℝ :=
  (g:ℝ)*k*∑ x,∑ D∈witnessSets b k,
    indicator (success (I x) Y D)*(1-(badPairs (marks x) Y D).card)

noncomputable def Z {N b : ℕ} (k : ℕ) (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) (c : C) : ℝ :=
  Zmark k I (fun x=>markColumns (I x) (marks x) c) Y

noncomputable def K {N b : ℕ} (k : ℕ) (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) : ℝ :=
  ∑ c,(Z k I marks Y c)^2

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
theorem marked_occurrence_eq {N b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (Y : Sample N b) (D : Finset (Fin b)) {i : Fin b} (hi : i∈D) (c : C) :
    markedOccurrence I (markColumns I marks c) Y D i =
      indicator (success I Y D ∧ c∈marks (Y i)) := by
  unfold markedOccurrence
  congr 1
  simp only [markColumns,Finset.mem_filter,success]
  apply propext
  constructor
  · rintro ⟨⟨hI,hc⟩,hrest⟩
    refine ⟨?_,hc⟩
    intro j hj
    by_cases he : j=i
    · subst j; exact hI
    · exact hrest j (Finset.mem_erase.mpr ⟨he,hj⟩)
  · rintro ⟨hI,hc⟩
    exact ⟨⟨hI i hi,hc⟩,fun j hj=>hI j (Finset.mem_erase.mp hj).2⟩

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
theorem badPairs_empty_disjoint {N b : ℕ} (marks : Fin N→Finset C)
    (Y : Sample N b) (D : Finset (Fin b)) (h : badPairs marks Y D=∅) :
    (↑D : Set (Fin b)).PairwiseDisjoint (fun i=>marks (Y i)) := by
  intro i hi j hj hne
  change i∈D at hi
  change j∈D at hj
  by_contra hd
  change ¬Disjoint (marks (Y i)) (marks (Y j)) at hd
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hm : (i,j)∈badPairs marks Y D := by simp [badPairs,slotPairs,hi,hj,hlt,hd]
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  · have hm : (j,i)∈badPairs marks Y D := by
      simp [badPairs,slotPairs,hi,hj,hlt,disjoint_comm,hd]
    rw [h] at hm
    exact Finset.notMem_empty _ hm

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
theorem witness_union_card {N b k g : ℕ} (I : Finset (Fin N))
    (marks : Fin N→Finset C) (Y : Sample N b) (D : Finset (Fin b))
    (hD : D∈witnessSets b k) (hs : success I Y D)
    (hg : ∀ y∈I,g≤(marks y).card) (hbad : badPairs marks Y D=∅) :
    g*k≤(D.biUnion (fun i=>marks (Y i))).card := by
  rw [Finset.card_biUnion (badPairs_empty_disjoint marks Y D hbad)]
  have h : ∑ _i∈D,g≤∑ i∈D,(marks (Y i)).card :=
    Finset.sum_le_sum (fun i hi=>hg _ (hs i hi))
  simpa [Finset.sum_const,nsmul_eq_mul,witnessSets_mem.mp hD,mul_comm] using h

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
theorem witness_union_subset {N b : ℕ} (I : Finset (Fin N))
    (marks : Fin N→Finset C) (Y : Sample N b) (D : Finset (Fin b)) (hs : success I Y D) :
    D.biUnion (fun i=>marks (Y i))⊆rowCover I marks Y := by
  intro c hc
  obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩,hc⟩

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
/-- Actual marked mass from a successful set of slots, restricted to
served marks U. This equality counts every occurrence separately. -/
theorem occurrence_mass_eq {N b : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (Y : Sample N b) (D : Finset (Fin b)) (U : Finset C) :
    ∑ i∈D,∑ c∈U,markedOccurrence I (markColumns I marks c) Y D i =
      indicator (success I Y D)*∑ i∈D,((marks (Y i)∩U).card:ℝ) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [marked_occurrence_eq I marks Y D hi]
  by_cases hs : success I Y D
  · have he : U.filter (fun c=>c∈marks (Y i))=marks (Y i)∩U := by ext c;simp [and_comm]
    simp only [indicator,hs,true_and,ite_eq_left,one_mul]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,he]
  · simp [indicator,hs]

omit [Fintype Row] [DecidableEq Row] [Fintype C] in
theorem penalty_mass_bound {N b k g : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (Y : Sample N b) (D : Finset (Fin b)) (U : Finset C)
    (hD : D∈witnessSets b k) (hg : ∀ y∈I,g≤(marks y).card)
    {ε : ℝ} (hε : 0≤ε)
    (hstop : ((rowCover I marks Y\U).card:ℝ)<(1-ε)*(g:ℝ)*k) :
    ε*(g:ℝ)*k*indicator (success I Y D)*(1-(badPairs marks Y D).card)≤
      ∑ i∈D,∑ c∈U,markedOccurrence I (markColumns I marks c) Y D i := by
  classical
  rw [occurrence_mass_eq]
  by_cases hs : success I Y D
  · have hi : indicator (success I Y D)=1 := by simp [indicator,hs]
    rw [hi,mul_one,one_mul]
    by_cases hbad : badPairs marks Y D=∅
    · have hc := witness_union_card I marks Y D hD hs hg hbad
      have hsub := witness_union_subset I marks Y D hs
      let T := D.biUnion (fun i=>marks (Y i))
      have hcard : ((T\U).card:ℝ)≤(rowCover I marks Y\U).card := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hsub (by rfl))
      have he : (T\U).card+(T∩U).card=T.card := Finset.card_sdiff_add_card_inter _ _
      have he' : ((T\U).card:ℝ)+(T∩U).card=T.card := by exact_mod_cast he
      have hc' : (g:ℝ)*k≤T.card := by exact_mod_cast hc
      have hsum : (T∩U).card=∑ i∈D,(marks (Y i)∩U).card := by
        have eq : T∩U=D.biUnion (fun i=>marks (Y i)∩U) := by
          ext c
          simp [T,Finset.mem_biUnion]
          aesop
        rw [eq,Finset.card_biUnion]
        intro i hi j hj hne
        exact (badPairs_empty_disjoint marks Y D hbad hi hj hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum' : ((T∩U).card:ℝ)=∑ i∈D,((marks (Y i)∩U).card:ℝ) := by exact_mod_cast hsum
      rw [←hsum',hbad,Finset.card_empty,Nat.cast_zero,sub_zero,mul_one]
      nlinarith
    · have hb : 1≤(badPairs marks Y D).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hbad)
      have hb' : (1:ℝ)≤(badPairs marks Y D).card := by exact_mod_cast hb
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hb')).trans (by positivity)
  · have hi : indicator (success I Y D)=0 := by simp [indicator,hs]
    rw [hi,mul_zero,zero_mul,zero_mul]


omit [DecidableEq Row] [Fintype C] in
theorem total_mass_eq {N b k : ℕ} (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) (U : Finset C) :
    ∑ c∈U,Z k I marks Y c =
      ∑ x,∑ D∈witnessSets b k,∑ i∈D,∑ c∈U,
        markedOccurrence (I x) (markColumns (I x) (marks x) c) Y D i := by
  unfold Z Zmark Zrow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.sum_comm]

omit [DecidableEq Row] [Fintype C] in
theorem penalty_total_mass {N b k g : ℕ} (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) (U : Finset C)
    (hg : ∀ x y, y∈I x→g≤(marks x y).card) {ε : ℝ} (hε : 0≤ε)
    (hstop : ∀ x,((rowCover (I x) (marks x) Y\U).card:ℝ)<(1-ε)*(g:ℝ)*k) :
    ε*Jprime g k I marks Y≤∑ c∈U,Z k I marks Y c := by
  unfold Jprime
  rw [total_mass_eq I marks Y U]
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  have h := penalty_mass_bound (I x) (marks x) Y D U hD (hg x) hε (hstop x)
  convert h using 1; ring

omit [DecidableEq Row] in
theorem served_mass_square {N b k : ℕ} (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) (U : Finset C) :
    (∑ c∈U,Z k I marks Y c)^2≤(U.card:ℝ)*K k I marks Y := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq U (fun _=>(1:ℝ)) (Z k I marks Y)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have hsub : ∑ c∈U,(Z k I marks Y c)^2≤K k I marks Y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _=>sq_nonneg _)
  exact hh.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

omit [DecidableEq Row] in
theorem K_nonneg {N b k : ℕ} (I : Row→Finset (Fin N))
    (marks : Row→Fin N→Finset C) (Y : Sample N b) : 0≤K k I marks Y :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

/-- Exact averaging of the signed linear score. -/
theorem average_sub {Ω : Type*} [Fintype Ω] (f g : Ω→ℝ) :
    average (fun ω=>f ω-g ω)=average f-average g := by
  unfold average
  rw [Finset.sum_sub_distrib,sub_div]

theorem exists_score_ge_average {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω→ℝ) :
    ∃ ω,average f≤f ω := by
  classical
  obtain ⟨ω,_,hω⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨ω,?_⟩
  unfold average
  have hh : ∑ z,f z≤(Fintype.card Ω:ℝ)*f ω := by
    calc
      _ ≤ ∑ _z : Ω,f ω := Finset.sum_le_sum (fun z _=>hω z (Finset.mem_univ _))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  apply (div_le_iff₀ (by positivity : 0<(Fintype.card Ω:ℝ))).mpr
  simpa [mul_comm] using hh

/-- Outcome and rows from the literal pair-penalized score. The
parameters A and C are actual means, not assumed pointwise bounds. -/
theorem greedy_score_outcome {N b k g : ℕ} (hN : 0<N) (hg : 0<g) (hk : 0<k)
    (I : Row→Finset (Fin N)) (marks : Row→Fin N→Finset C)
    (hm : ∀ x y,y∈I x→g≤(marks x y).card) {ε : ℝ} (hε0 : 0<ε) (hε1 : ε<1)
    (hA : 0<average (fun Y : Sample N b=>Jprime g k I marks Y))
    (hC : 0<average (fun Y : Sample N b=>K k I marks Y)) :
    ∃ Y : Sample N b,∃ rows : Finset Row,
      (rows.card:ℝ)*((1-ε)*(g:ℝ)*k)≤(coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card ∧
      ε^2*(average (fun Y : Sample N b=>Jprime g k I marks Y))^2/
        average (fun Y : Sample N b=>K k I marks Y)≤
        (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card := by
  classical
  let A := average (fun Y : Sample N b=>Jprime g k I marks Y)
  let B := average (fun Y : Sample N b=>K k I marks Y)
  have hA' : 0<A := hA
  have hB' : 0<B := hC
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨Y,hY⟩ := exists_score_ge_average
    (fun Y : Sample N b=>2*B*Jprime g k I marks Y-A*K k I marks Y)
  rw [average_sub,average_mul_const,average_mul_const] at hY
  change 2*B*A-A*B≤_ at hY
  let J := Jprime g k I marks Y
  let V := K k I marks Y
  change 2*B*A-A*B≤2*B*J-A*V at hY
  have hV0 : 0≤V := K_nonneg I marks Y
  have hJ : 0<J := by
    by_contra! h
    have h01 := mul_nonneg hA'.le hV0
    have h02 := mul_nonpos_of_nonneg_of_nonpos hB'.le h
    have h03 := mul_pos hA' hB'
    nlinarith
  have hratio : A^2*V≤B*J^2 := by
    have h1 := mul_le_mul_of_nonneg_left hY hA'.le
    have h2 := mul_nonneg hB'.le (sq_nonneg (J-A))
    nlinarith
  have ht : 0<(1-ε)*(g:ℝ)*k :=
    mul_pos (mul_pos (sub_pos.mpr hε1) (by exact_mod_cast hg)) (by exact_mod_cast hk)
  obtain ⟨rows,hrows,hstop⟩ := greedyRows (fun x=>rowCover (I x) (marks x) Y) _ ht
  let U := coveredRows (fun x=>rowCover (I x) (marks x) Y) rows
  have hmass : ε*J≤∑ c∈U,Z k I marks Y c := penalty_total_mass I marks Y U hm hε0.le hstop
  have hsq := (pow_le_pow_left₀ (mul_nonneg hε0.le hJ.le) hmass 2).trans
    (served_mass_square I marks Y U)
  change (ε*J)^2≤(U.card:ℝ)*V at hsq
  have hV : 0<V := by
    by_contra! h
    have he : V=0 := le_antisymm h hV0
    rw [he,mul_zero] at hsq
    have hp := mul_pos hε0 hJ
    nlinarith
  refine ⟨Y,rows,hrows,?_⟩
  change ε^2*A^2/B≤(U.card:ℝ)
  apply (div_le_iff₀ hB').mpr
  apply le_of_mul_le_mul_right _ hV
  calc
    _ = ε^2*(A^2*V) := by ring
    _ ≤ ε^2*(B*J^2) := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    _ = B*(ε*J)^2 := by ring
    _ ≤ B*((U.card:ℝ)*V) := mul_le_mul_of_nonneg_left hsq hB'.le
    _ = _ := by ring


theorem success_average {N b : ℕ} (hN : 0<N) (I : Finset (Fin N))
    (D : Finset (Fin b)) :
    average (fun Y : Sample N b=>indicator (success I Y D))=((I.card:ℝ)/N)^D.card := by
  classical
  let S (j : Fin b) := if j∈D then I else Finset.univ
  have he : ∀ Y : Sample N b,success I Y D ↔ ∀ j,Y j∈S j := by
    intro Y
    unfold success
    constructor
    · intro h j
      by_cases hj : j∈D <;> simp [S,hj,h]
    · intro h j hj
      simpa [S,hj] using h j
  simp_rw [he]
  rw [require_probability hN]
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [←Finset.prod_subset (Finset.subset_univ D) (fun j _ hj=>by simp [S,hj,hN'])]
  rw [←Finset.prod_const]
  exact Finset.prod_congr rfl (fun j hj=>by simp [S,hj])

/-- Two distinct fixed positions with separate reference sets, and
the remaining positions in I. Exact finite product probability. -/
theorem two_slot_average {N b : ℕ} (hN : 0<N)
    (I A B : Finset (Fin N)) (D : Finset (Fin b)) {i j : Fin b}
    (hi : i∈D) (hj : j∈D) (hne : i≠j) :
    average (fun Y : Sample N b=>indicator (Y i∈A ∧ Y j∈B ∧
      ∀ t∈(D.erase i).erase j,Y t∈I))=
      ((A.card:ℝ)/N)*((B.card:ℝ)/N)*((I.card:ℝ)/N)^(D.card-2) := by
  classical
  let S (t : Fin b) := if t=i then A else if t=j then B else if t∈D then I else Finset.univ
  have he : ∀ Y : Sample N b,(Y i∈A ∧ Y j∈B ∧
      ∀ t∈(D.erase i).erase j,Y t∈I) ↔ ∀ t,Y t∈S t := by
    intro Y
    constructor
    · rintro ⟨ha,hb,hrest⟩ t
      by_cases hti : t=i
      · subst t;simpa [S] using ha
      · by_cases htj : t=j
        · subst t;simpa [S,hne.symm] using hb
        · by_cases htD : t∈D
          · simpa [S,hti,htj,htD] using hrest t (Finset.mem_erase.mpr ⟨htj,Finset.mem_erase.mpr ⟨hti,htD⟩⟩)
          · simp [S,hti,htj,htD]
    · intro h
      refine ⟨by simpa [S] using h i,by simpa [S,hne.symm] using h j,?_⟩
      intro t ht
      obtain ⟨htj,ht'⟩ := Finset.mem_erase.mp ht
      obtain ⟨hti,htD⟩ := Finset.mem_erase.mp ht'
      simpa [S,hti,htj,htD] using h t
  simp_rw [he]
  rw [require_probability hN]
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hsplit :
      ∏ t : Fin b,((S t).card:ℝ)/N=
      ∏ t∈D,((S t).card:ℝ)/N := by
    symm
    apply Finset.prod_subset (Finset.subset_univ D)
    intro t _ ht
    have hti : t≠i := fun e=>ht (e.symm ▸ hi)
    have htj : t≠j := fun e=>ht (e.symm ▸ hj)
    simp [S,hti,htj,ht,hN']
  rw [hsplit,←Finset.mul_prod_erase _ _ hi]
  have hj' : j∈D.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  rw [←Finset.mul_prod_erase _ _ hj']
  have hc : (∏ t∈(D.erase i).erase j,((S t).card:ℝ)/N)=
      ((I.card:ℝ)/N)^(D.card-2) := by
    rw [←show ((D.erase i).erase j).card=D.card-2 by
      rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi];omega,←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro t ht
    obtain ⟨htj,ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨hti,htD⟩ := Finset.mem_erase.mp ht'
    simp [S,hti,htj,htD]
  rw [hc]
  simp [S,hne.symm,mul_assoc]

omit [Fintype C] in
def conflictColumns {N : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (a : Fin N) : Finset (Fin N) :=
  I.filter (fun y=>¬Disjoint (marks a) (marks y))

omit [Fintype C] in
theorem conflictColumns_card {N : ℕ} (I : Finset (Fin N)) (marks : Fin N→Finset C)
    (a : Fin N) (g ell : ℕ) (ha : (marks a).card≤2*g)
    (hdeg : ∀ c,(markColumns I marks c).card≤ell) :
    (conflictColumns I marks a).card≤2*g*ell := by
  have he : conflictColumns I marks a=(marks a).biUnion (markColumns I marks) := by
    ext y
    simp only [conflictColumns,Finset.mem_filter,Finset.not_disjoint_iff,Finset.mem_biUnion,markColumns]
    constructor
    · rintro ⟨hy,c,hc,hcy⟩
      exact ⟨c,hc,hy,hcy⟩
    · rintro ⟨c,hc,hy,hcy⟩
      exact ⟨hy,c,hc,hcy⟩
  rw [he]
  calc
    _ ≤ ∑ c∈marks a,(markColumns I marks c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c∈marks a,ell := Finset.sum_le_sum (fun c _=>hdeg c)
    _ ≤ _ := by simp [Finset.sum_const]; exact Nat.mul_le_mul_right ell ha

omit [Fintype C] in
theorem successful_pair_average {N b : ℕ} (hN : 0<N)
    (I : Finset (Fin N)) (marks : Fin N→Finset C) (g ell : ℕ)
    (hm : ∀ y∈I,(marks y).card≤2*g) (hdeg : ∀ c,(markColumns I marks c).card≤ell)
    (D : Finset (Fin b)) {i j : Fin b} (hi : i∈D) (hj : j∈D) (hne : i≠j) :
    average (fun Y : Sample N b=>indicator (success I Y D ∧
      ¬Disjoint (marks (Y i)) (marks (Y j))))≤
      ((I.card:ℝ)/N)*((2*g*ell:ℕ):ℝ)/N*((I.card:ℝ)/N)^(D.card-2) := by
  classical
  let P (Y : Sample N b) (a : Fin N) := Y i∈({a}:Finset (Fin N)) ∧
    Y j∈conflictColumns I marks a ∧ ∀ t∈(D.erase i).erase j,Y t∈I
  have he : ∀ Y : Sample N b,
      indicator (success I Y D ∧ ¬Disjoint (marks (Y i)) (marks (Y j)))=
        ∑ a∈I,indicator (P Y a) := by
    intro Y
    by_cases hY : Y i∈I
    · rw [Finset.sum_eq_single (Y i)]
      · congr 1
        apply propext
        unfold P conflictColumns success
        simp only [Finset.mem_singleton, true_and,Finset.mem_filter]
        constructor
        · rintro ⟨h,hc⟩
          exact ⟨⟨h j hj,hc⟩,fun t ht=>h t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2⟩
        · rintro ⟨⟨hjI,hc⟩,hr⟩
          refine ⟨?_,hc⟩
          intro t ht
          by_cases hti : t=i
          · subst t;exact hY
          · by_cases htj : t=j
            · subst t;exact hjI
            · exact hr t (Finset.mem_erase.mpr ⟨htj,Finset.mem_erase.mpr ⟨hti,ht⟩⟩)
      · intro a _ hne'
        have hh : ¬P Y a := by unfold P;simp [hne'.symm] 
        simp [indicator,hh]
      · exact fun h=> (h hY).elim
    · have hh : ¬(success I Y D ∧ ¬Disjoint (marks (Y i)) (marks (Y j))) :=
        fun h=>hY (h.1 i hi)
      rw [show indicator _=0 by simp [indicator,hh]]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      have hh' : ¬P Y a := by
        intro h
        have eq := Finset.mem_singleton.mp h.1
        exact hY (eq.symm ▸ ha)
      simp [indicator,hh']
  simp_rw [he]
  rw [average_sum]
  calc
    _ = ∑ a∈I,(1:ℝ)/N*((conflictColumns I marks a).card:ℝ)/N*((I.card:ℝ)/N)^(D.card-2) := by
      apply Finset.sum_congr rfl
      intro a _
      have h := two_slot_average hN I ({a}:Finset (Fin N)) (conflictColumns I marks a) D hi hj hne
      simp only [P,Finset.card_singleton,Nat.cast_one] at h ⊢
      convert h using 1; ring
    _ ≤ ∑ _a∈I,(1:ℝ)/N*((2*g*ell:ℕ):ℝ)/N*((I.card:ℝ)/N)^(D.card-2) := by
      apply Finset.sum_le_sum
      intro a ha
      have hc : ((conflictColumns I marks a).card:ℝ)≤((2*g*ell:ℕ):ℝ) :=
        by exact_mod_cast conflictColumns_card I marks a g ell (hm a ha) hdeg
      gcongr
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring


omit [Fintype C] in
theorem pair_penalty_average {N b : ℕ} (hN : 0<N)
    (I : Finset (Fin N)) (marks : Fin N→Finset C) (g ell : ℕ)
    (hm : ∀ y∈I,(marks y).card≤2*g) (hdeg : ∀ c,(markColumns I marks c).card≤ell)
    (D : Finset (Fin b)) :
    average (fun Y : Sample N b=>indicator (success I Y D)*(badPairs marks Y D).card)≤
      (D.card.choose 2:ℝ)*
        (((I.card:ℝ)/N)*((2*g*ell:ℕ):ℝ)/N*((I.card:ℝ)/N)^(D.card-2)) := by
  classical
  have he : ∀ Y : Sample N b,indicator (success I Y D)*(badPairs marks Y D).card=
      ∑ p∈slotPairs D,indicator (success I Y D ∧
        ¬Disjoint (marks (Y p.1)) (marks (Y p.2))) := by
    intro Y
    unfold badPairs
    rw [show ((Finset.filter (fun p=>¬Disjoint (marks (Y p.1)) (marks (Y p.2)))
        (slotPairs D)).card:ℝ)=
        ∑ p∈slotPairs D,indicator (¬Disjoint (marks (Y p.1)) (marks (Y p.2))) by
      calc
        _ = ∑ _p∈(slotPairs D).filter (fun p=>¬Disjoint (marks (Y p.1)) (marks (Y p.2))),(1:ℝ) := by simp
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          unfold indicator
          by_cases h : Disjoint (marks (Y p.1)) (marks (Y p.2)) <;> simp [h]]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact indicator_mul _ _
  simp_rw [he]
  rw [average_sum]
  calc
    _ ≤ ∑ _p∈slotPairs D,
        ((I.card:ℝ)/N)*((2*g*ell:ℕ):ℝ)/N*((I.card:ℝ)/N)^(D.card-2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hm' := Finset.mem_filter.mp hp
      have ht := Finset.mem_product.mp hm'.1
      exact successful_pair_average hN I marks g ell hm hdeg D ht.1 ht.2 hm'.2.ne
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,slotPairs_card]

omit [DecidableEq Row] [Fintype C] in
theorem Jprime_average_lower {N b k g ell T : ℕ} (hN : 0<N) (hk : 2≤k)
    (hT : 0<T) (I : Row→Finset (Fin N)) (marks : Row→Fin N→Finset C)
    (hcard : ∀ x,(I x).card=T)
    (hm : ∀ x y,y∈I x→(marks x y).card≤2*g)
    (hdeg : ∀ x c,(markColumns (I x) (marks x) c).card≤ell) :
    (g:ℝ)*k*(Fintype.card Row:ℝ)*(b.choose k:ℝ)*((T:ℝ)/N)^k*
      (1-(k.choose 2:ℝ)*(2*g*ell:ℕ)/T)≤
      average (fun Y : Sample N b=>Jprime g k I marks Y) := by
  classical
  let p : ℝ := (T:ℝ)/N
  let η : ℝ := (k.choose 2:ℝ)*(2*g*ell:ℕ)/T
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hT' : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
  have hpen : ∀ x D,D∈witnessSets b k→
      average (fun Y : Sample N b=>indicator (success (I x) Y D)*(badPairs (marks x) Y D).card)
      ≤p^k*η := by
    intro x D hD
    have h := pair_penalty_average hN (I x) (marks x) g ell (hm x) (hdeg x) D
    rw [witnessSets_mem.mp hD,hcard x] at h
    apply h.trans
    change (k.choose 2:ℝ)*(p*((2*g*ell:ℕ):ℝ)/N*p^(k-2))≤p^k*η
    have hk' : k=k-2+2 := by omega
    have hp : p^k=p^(k-2)*p^2 := by rw [←pow_add,←hk']
    rw [hp]
    dsimp only [η,p]
    apply le_of_eq
    field_simp
  unfold Jprime
  rw [average_mul_const,average_sum]
  simp_rw [average_sum]
  have hlocal : ∀ x D,D∈witnessSets b k→p^k*(1-η)≤
      average (fun Y : Sample N b=>indicator (success (I x) Y D)*(1-(badPairs (marks x) Y D).card)) := by
    intro x D hD
    simp only [mul_sub,mul_one,average_sub]
    have he := success_average hN (I x) D
    rw [hcard x,witnessSets_mem.mp hD] at he
    change average _=p^k at he
    rw [he]
    linarith [hpen x D hD]
  have hsum : (Fintype.card Row:ℝ)*(b.choose k:ℝ)*(p^k*(1-η))≤
      ∑ x,∑ D∈witnessSets b k,
        average (fun Y : Sample N b=>indicator (success (I x) Y D)*(1-(badPairs (marks x) Y D).card)) := by
    calc
      _ = ∑ _x : Row,∑ _D∈witnessSets b k,p^k*(1-η) := by
        simp [Finset.sum_const,nsmul_eq_mul,witnessSets_card,mul_assoc]
      _ ≤ _ := Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun D hD=>hlocal x D hD))
  have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(g:ℝ)*k)
  convert hh using 1; ring

end SharpSparseBases.WeightedGreedy
