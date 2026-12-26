module
public import SharpSparseBases.IntegerApplications

/-! Optional positive-summand version of the two-factor integer application.
Translate the target by two and both selected summands by one; the bounded
initial targets 2 and 3 need only the two extra values 1,2. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

theorem positive_integer_two_upper (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,2≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Finset ℕ,
      (∀ b∈B,0<b) ∧ NatBasisCovers 2 (↑(A n)) (↑B) ∧
      (B.card:ℝ)≤(1+δ)*sparseScale 2 (N n) (A n).card := by
  classical
  let S (n : ℕ) := ((A n).filter fun a=>4≤a).image fun a=>a-2
  let I (n : ℕ) := Finset.Icc 2 (N n)
  let A' (n : ℕ) := padWithin (S n) (I n) (A n).card
  have hr := sparse_m_ratio_zero (h:=2) (by decide) N (fun n ↦ (A n).card) hN hm hu hus
  have hpad : ∀ᶠ n in atTop, S n⊆A' n ∧ (A' n).card=(A n).card := by
    filter_upwards [hA,hN.eventually_ge_atTop 2,hr.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hAn hNn hrn
    apply padWithin_spec
    refine ⟨?_,Finset.card_image_le.trans (Finset.card_filter_le _ _),?_⟩
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha,ha4⟩ := Finset.mem_filter.mp ha
      have h := (hAn a ha).2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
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
  have H := prime_application (e:=0) N A' hN hA' hm' hu' hus'
  have hs := sparseScale_atTop (h:=2) (by decide) N (fun n ↦ (A n).card) hN hm hu hus
  intro δ hδ
  filter_upwards [H (δ/2) (by positivity),hpad,hA,hs.eventually_ge_atTop (4/δ)] with n hbox hp ha hscale
  obtain ⟨P,D,_,hcov,hcost,_⟩ := hbox
  let Q := (P∪D).image fun a=>a+1
  let B := Q∪{1,2}
  refine ⟨B,?_,?_,?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hb|hb
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
      omega
    · simp at hb; omega
  · intro a ha'
    by_cases ha4 : 4≤a
    · have hS : a-2∈S n := Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha',ha4⟩,rfl⟩
      obtain ⟨t,ht,y,hy,he⟩ := hcov (a-2) (hp.1 hS)
      refine ⟨![t 0+1,y+1],?_,?_⟩
      · intro i; fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_union_left _ (ht 0),rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_union_right _ hy,rfl⟩)
      · have hh : t 0+y=a-2 := by simpa using he
        simp [Fin.sum_univ_two]; omega
    · have h2 := (ha a ha').1
      have h3 : a=2 ∨ a=3 := by omega
      rcases h3 with rfl|rfl
      · refine ⟨![1,1],?_,by norm_num [Fin.sum_univ_two]⟩
        intro i; fin_cases i <;> exact Finset.mem_union_right _ (by simp)
      · refine ⟨![1,2],?_,by norm_num [Fin.sum_univ_two]⟩
        intro i; fin_cases i <;> exact Finset.mem_union_right _ (by simp)
  · have hB : B.card≤P.card+D.card+2 := by
      calc
        _ ≤ Q.card+({1,2}:Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ (P∪D).card+2 := by simp; exact Finset.card_image_le
        _ ≤ _ := by have := Finset.card_union_le P D; omega
    have hB' : (B.card:ℝ)≤P.card+D.card+2 := by exact_mod_cast hB
    rw [hp.2] at hcost
    have hscale' : 4≤sparseScale 2 (N n) (A n).card*δ := (div_le_iff₀ hδ).mp hscale
    nlinarith

end SharpSparseBases
