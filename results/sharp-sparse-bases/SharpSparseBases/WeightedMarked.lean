module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-! # Actual marked last-column witnesses
Outcomes are lists of independent uniform column draws indexed by
sample positions; repetitions of a column remain distinct positions.
An occurrence is a successful k-set together with its distinguished
position carrying the specified mark. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

abbrev Sample (N b : ℕ) := Fin b → Fin N

noncomputable def average {Ω : Type*} [Fintype Ω] (f : Ω→ℝ) : ℝ :=
  (∑ ω,f ω)/(Fintype.card Ω:ℝ)

theorem average_sum {Ω V : Type*} [Fintype Ω] (S : Finset V)
    (f : V→Ω→ℝ) : average (fun ω=>∑ i∈S,f i ω)=∑ i∈S,average (f i) := by
  unfold average
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem average_mul_const {Ω : Type*} [Fintype Ω] (f : Ω→ℝ) (a : ℝ) :
    average (fun ω=>a*f ω)=a*average f := by
  unfold average
  rw [←Finset.mul_sum]
  ring

theorem average_mono {Ω : Type*} [Fintype Ω] (f g : Ω→ℝ) (h : ∀ ω,f ω≤g ω) :
    average f≤average g := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _=>h ω)) (by positivity)

noncomputable def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  classical
  unfold indicator
  split <;> norm_num

theorem average_indicator {Ω : Type*} [Fintype Ω] (p : Ω→Prop) [DecidablePred p] :
    average (fun ω=>indicator (p ω)) =
      ((Finset.univ.filter p).card:ℝ)/(Fintype.card Ω:ℝ) := by
  classical
  unfold average
  congr 1
  calc
    _ = ∑ _a ∈ Finset.univ.filter p,(1:ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      unfold indicator
      by_cases h : p a <;> simp [h]
    _ = _ := by simp

theorem require_probability {N b : ℕ} (_hN : 0<N) (S : Fin b→Finset (Fin N)) :
    average (fun Y : Sample N b=>indicator (∀ j,Y j∈S j))=
      ∏ j,((S j).card:ℝ)/(N:ℝ) := by
  classical
  rw [average_indicator]
  have e : (Finset.univ.filter (fun Y : Sample N b=>∀ j,Y j∈S j))=Fintype.piFinset S := by
    ext Y
    simp
  rw [e,Fintype.card_piFinset,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def witnessSets (b k : ℕ) : Finset (Finset (Fin b)) :=
  Finset.univ.powersetCard k

@[simp] theorem witnessSets_mem {b k : ℕ} {D : Finset (Fin b)} :
    D∈witnessSets b k ↔ D.card=k := by simp [witnessSets]

theorem witnessSets_card (b k : ℕ) : (witnessSets b k).card=b.choose k := by
  simp [witnessSets,Finset.card_powersetCard]

noncomputable def success {N b : ℕ} (I : Finset (Fin N)) (Y : Sample N b)
    (D : Finset (Fin b)) : Prop := ∀ j∈D,Y j∈I

noncomputable def markedOccurrence {N b : ℕ} (I Ic : Finset (Fin N)) (Y : Sample N b)
    (D : Finset (Fin b)) (i : Fin b) : ℝ :=
  indicator (Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I)

noncomputable def Zrow {N b : ℕ} (k : ℕ) (I Ic : Finset (Fin N))
    (Y : Sample N b) : ℝ :=
  ∑ D∈witnessSets b k,∑ i∈D,markedOccurrence I Ic Y D i

noncomputable def Zmark {N b : ℕ} {Row : Type*} [Fintype Row] (k : ℕ)
    (I Ic : Row→Finset (Fin N)) (Y : Sample N b) : ℝ :=
  ∑ x,Zrow k (I x) (Ic x) Y

theorem Zrow_nonneg {N b k : ℕ} (I Ic : Finset (Fin N)) (Y : Sample N b) :
    0≤Zrow k I Ic Y := by
  unfold Zrow markedOccurrence
  exact Finset.sum_nonneg (fun D _=>Finset.sum_nonneg (fun i _=>indicator_nonneg _))

theorem Zmark_nonneg {N b k : ℕ} {Row : Type*} [Fintype Row]
    (I Ic : Row→Finset (Fin N)) (Y : Sample N b) : 0≤Zmark k I Ic Y :=
  Finset.sum_nonneg (fun _x _=>Zrow_nonneg _ _ _)

/-- Exact probability for one distinguished k-set. The distinguished
position is not double counted even if columns repeat. -/
theorem markedOccurrence_average {N b : ℕ} (hN : 0<N)
    (I Ic : Finset (Fin N)) (D : Finset (Fin b)) {i : Fin b} (hi : i∈D) :
    average (fun Y=>markedOccurrence I Ic Y D i)=
      ((Ic.card:ℝ)/N)*((I.card:ℝ)/N)^(D.card-1) := by
  classical
  let S (j : Fin b) := if j=i then Ic else if j∈D then I else Finset.univ
  have he : ∀ Y : Sample N b,
      (Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I) ↔ ∀ j,Y j∈S j := by
    intro Y
    constructor
    · rintro ⟨h0,h1⟩ j
      by_cases hj : j=i
      · subst j; simpa [S] using h0
      · by_cases hd : j∈D
        · simpa [S,hj,hd] using h1 j (Finset.mem_erase.mpr ⟨hj,hd⟩)
        · simp [S,hj,hd]
    · intro h
      refine ⟨by simpa [S] using h i,?_⟩
      intro j hj
      obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hj
      simpa [S,hne,hd] using h j
  unfold markedOccurrence
  simp_rw [he]
  rw [require_probability hN]
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hsplit :
      ∏ j : Fin b,((S j).card:ℝ)/N =
      ∏ j∈D,((S j).card:ℝ)/N := by
    symm
    apply Finset.prod_subset (Finset.subset_univ D)
    intro j _ hj
    have hne : j≠i := fun e=>hj (e.symm ▸ hi)
    simp [S,hne,hj,hN']
  rw [hsplit,←Finset.mul_prod_erase _ _ hi]
  have hc : (∏ j∈D.erase i,((S j).card:ℝ)/N)=((I.card:ℝ)/N)^(D.card-1) := by
    rw [←Finset.card_erase_of_mem hi,←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hj
    simp [S,hne,hd]
  rw [hc]
  simp [S]

theorem Zrow_average {N b k : ℕ} (hN : 0<N)
    (I Ic : Finset (Fin N)) :
    average (fun Y : Sample N b=>Zrow k I Ic Y)=
      (k:ℝ)*(b.choose k:ℝ)*((Ic.card:ℝ)/N)*((I.card:ℝ)/N)^(k-1) := by
  classical
  unfold Zrow
  rw [average_sum]
  simp_rw [average_sum]
  calc
    _ = ∑ D∈witnessSets b k,(k:ℝ)*((Ic.card:ℝ)/N)*((I.card:ℝ)/N)^(k-1) := by
      apply Finset.sum_congr rfl
      intro D hD
      have hk := witnessSets_mem.mp hD
      rw [←hk]
      calc
        _ = ∑ _i∈D,((Ic.card:ℝ)/N)*((I.card:ℝ)/N)^(D.card-1) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact markedOccurrence_average hN _ _ _ hi
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,witnessSets_card]; ring


theorem indicator_mul (p q : Prop) : indicator p*indicator q=indicator (p∧q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator,hp,hq]

theorem indicator_mono {p q : Prop} (h : p→q) : indicator p ≤ indicator q := by
  classical
  by_cases hp : p
  · simp [indicator,hp,h hp]
  · have e : indicator p=0 := by simp [indicator,hp]
    rw [e]
    exact indicator_nonneg q

theorem repeated_occurrence_bound {N b : ℕ} (hN : 0<N) {I Ic : Finset (Fin N)}
    (hc : Ic⊆I) (D E : Finset (Fin b)) {i j : Fin b} (hi : i∈D) (_hj : j∈E) :
    average (fun Y=>markedOccurrence I Ic Y D i*markedOccurrence I Ic Y E j)≤
      average (fun Y=>markedOccurrence I Ic Y D i)*((I.card:ℝ)/N)^(E\D).card := by
  have h : ∀ Y : Sample N b,markedOccurrence I Ic Y D i*markedOccurrence I Ic Y E j≤
      markedOccurrence I Ic Y (D∪E) i := by
    intro Y
    unfold markedOccurrence
    rw [indicator_mul]
    apply indicator_mono
    rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    refine ⟨h1,?_⟩
    intro t ht
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    rcases Finset.mem_union.mp ht with hD|hE
    · exact h2 t (Finset.mem_erase.mpr ⟨hne,hD⟩)
    · by_cases h : t=j
      · subst t; exact hc h3
      · exact h4 t (Finset.mem_erase.mpr ⟨h,hE⟩)
  have he := average_mono _ _ h
  apply he.trans
  rw [markedOccurrence_average hN I Ic (D∪E) (Finset.mem_union_left E hi),
      markedOccurrence_average hN I Ic D hi]
  have hp : D.card≤(D∪E).card := Finset.card_le_card Finset.subset_union_left
  have hu := Finset.card_union_add_card_inter D E
  have hs := Finset.card_sdiff_add_card_inter E D
  rw [Finset.inter_comm E D] at hs
  have hD : 0<D.card := Finset.card_pos.mpr ⟨i,hi⟩
  have heq : (D∪E).card-1=D.card-1+(E\D).card := by omega
  rw [heq,pow_add,mul_assoc]

/-- Number of second witnesses having j fresh positions is bounded by
the actual choices of deleted positions and fresh positions. -/
theorem fresh_count_le {b k : ℕ} (D : Finset (Fin b)) (hD : D.card=k) (j : ℕ) :
    ((witnessSets b k).filter (fun E=>(E\D).card=j)).card≤k.choose j*b.choose j := by
  classical
  let S := (witnessSets b k).filter (fun E=>(E\D).card=j)
  let P := (D.powersetCard j) ×ˢ (Finset.univ.powersetCard j : Finset (Finset (Fin b)))
  have h : S.card≤P.card := by
    apply Finset.card_le_card_of_injOn (fun E=>(D\E,E\D))
    · intro E hE
      obtain ⟨he,hj⟩ := Finset.mem_filter.mp hE
      have hk := witnessSets_mem.mp he
      have h1 := Finset.card_sdiff_add_card_inter D E
      have h2 := Finset.card_sdiff_add_card_inter E D
      rw [Finset.inter_comm E D] at h2
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by change (D\E).card=j; omega⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hj⟩⟩
    · intro E _ F _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      ext x
      by_cases hx : x∈D
      · have e := Finset.ext_iff.mp h1 x
        simp [hx] at e
        simpa using not_congr e
      · have e := Finset.ext_iff.mp h2 x
        simpa [hx] using e
  simpa [S,P,Finset.card_product,Finset.card_powersetCard,hD] using h

noncomputable def overlapSum (b k : ℕ) (p : ℝ) : ℝ :=
  ∑ j∈Finset.range (k+1),(k.choose j:ℝ)*(b.choose j:ℝ)*p^j

theorem fresh_weight_bound {b k : ℕ} (D : Finset (Fin b)) (hD : D.card=k)
    (p : ℝ) (hp : 0≤p) :
    ∑ E∈witnessSets b k,p^(E\D).card≤overlapSum b k p := by
  classical
  have hmap : ∀ E∈witnessSets b k,(E\D).card∈Finset.range (k+1) := by
    intro E hE
    have he := witnessSets_mem.mp hE
    have hs := Finset.card_le_card (Finset.sdiff_subset (s:=E) (t:=D))
    rw [Finset.mem_range]
    omega
  rw [←Finset.sum_fiberwise_of_maps_to hmap (fun E=>p^(E\D).card)]
  unfold overlapSum
  apply Finset.sum_le_sum
  intro j _
  have he : ∑ E∈(witnessSets b k).filter (fun E=>(E\D).card=j),p^(E\D).card =
      (((witnessSets b k).filter (fun E=>(E\D).card=j)).card:ℝ)*p^j := by
    calc
      _ = ∑ _E∈(witnessSets b k).filter (fun E=>(E\D).card=j),p^j := by
        apply Finset.sum_congr rfl
        intro E hE
        rw [(Finset.mem_filter.mp hE).2]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fresh_count_le D hD j) (pow_nonneg hp _)


theorem repeated_row_second_moment {N b k : ℕ} (hN : 0<N) {I Ic : Finset (Fin N)}
    (hc : Ic⊆I) :
    average (fun Y : Sample N b=>(Zrow k I Ic Y)^2)≤
      average (fun Y : Sample N b=>Zrow k I Ic Y)*(k:ℝ)*overlapSum b k ((I.card:ℝ)/N) := by
  classical
  let p : ℝ := (I.card:ℝ)/N
  let a (D : Finset (Fin b)) (i : Fin b) := average (fun Y=>markedOccurrence I Ic Y D i)
  have hnon (D : Finset (Fin b)) (i : Fin b) : 0≤a D i := by
    unfold a average markedOccurrence
    exact div_nonneg (Finset.sum_nonneg (fun _ _=>indicator_nonneg _)) (by positivity)
  have hsplit :
      average (fun Y : Sample N b=>(Zrow k I Ic Y)^2)=
      ∑ D∈witnessSets b k,∑ i∈D,∑ E∈witnessSets b k,∑ j∈E,
        average (fun Y=>markedOccurrence I Ic Y D i*markedOccurrence I Ic Y E j) := by
    unfold Zrow
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    simp_rw [average_sum]
    simp_rw [mul_comm]
  rw [hsplit]
  have hfirst : average (fun Y : Sample N b=>Zrow k I Ic Y)=
      ∑ D∈witnessSets b k,∑ i∈D,a D i := by
    unfold Zrow
    simp_rw [average_sum]
    rfl
  rw [hfirst]
  rw [mul_assoc,Finset.sum_mul]
  -- Factor each fixed first occurrence out of the inner bound.
  apply Finset.sum_le_sum
  intro D hD
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hb :
      ∑ E∈witnessSets b k,∑ j∈E,
        average (fun Y=>markedOccurrence I Ic Y D i*markedOccurrence I Ic Y E j)≤
        ∑ E∈witnessSets b k,(k:ℝ)*(a D i*p^(E\D).card) := by
    apply Finset.sum_le_sum
    intro E hE
    calc
      _ ≤ ∑ _j∈E,a D i*p^(E\D).card := by
        apply Finset.sum_le_sum
        intro j hj
        exact repeated_occurrence_bound hN hc D E hi hj
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,witnessSets_mem.mp hE]
  refine hb.trans ?_
  simp only [←mul_assoc,←Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (fresh_weight_bound D (witnessSets_mem.mp hD) p (by positivity))
    (mul_nonneg (Nat.cast_nonneg k) (hnon D i))
  convert hh using 1; ring


theorem overlapSum_exp (b k : ℕ) {p : ℝ} (hp : 0≤p) :
    overlapSum b k p≤Real.exp (2*Real.sqrt ((k:ℝ)*b*p)) := by
  let x := Real.sqrt ((k:ℝ)*b*p)
  let a (j : ℕ) : ℝ := x^j/(j.factorial:ℝ)
  have hx : 0≤x := Real.sqrt_nonneg _
  have ha : ∀ j,0≤a j := fun j=>div_nonneg (pow_nonneg hx _) (by positivity)
  have hsq : x^2=(k:ℝ)*b*p := Real.sq_sqrt (by positivity)
  have hb : overlapSum b k p≤∑ j∈Finset.range (k+1),(a j)^2 := by
    unfold overlapSum
    apply Finset.sum_le_sum
    intro j _
    have hk : (k.choose j:ℝ)≤(k:ℝ)^j/(j.factorial:ℝ) := Nat.choose_le_pow_div j k
    have hb : (b.choose j:ℝ)≤(b:ℝ)^j/(j.factorial:ℝ) := Nat.choose_le_pow_div j b
    calc
      _ ≤ ((k:ℝ)^j/(j.factorial:ℝ))*((b:ℝ)^j/(j.factorial:ℝ))*p^j :=
        mul_le_mul_of_nonneg_right (mul_le_mul hk hb (by positivity) (by positivity)) (pow_nonneg hp _)
      _ = _ := by
        unfold a
        have hf : (j.factorial:ℝ)≠0 := by positivity
        field_simp
        rw [←mul_pow,←mul_pow,←hsq,←pow_mul,←pow_mul,Nat.mul_comm]
  have hdiag : (∑ j∈Finset.range (k+1),(a j)^2)≤
      (∑ j∈Finset.range (k+1),a j)^2 := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _=>ha i) hj) (ha j)
  have hsum : ∑ j∈Finset.range (k+1),a j≤Real.exp x := Real.sum_le_exp_of_nonneg hx _
  calc
    _ ≤ _ := hb.trans hdiag
    _ ≤ Real.exp x^2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _=>ha i)) hsum _
    _ = _ := by rw [pow_two,←Real.exp_add]; congr 1; ring

end SharpSparseBases.WeightedMarked
