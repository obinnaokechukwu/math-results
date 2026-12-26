module
public import SharpSparseBases.AlgorithmTwoCandidate
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.UnweightedWitness
import Mathlib.Tactic

/-! # Direct two-factor candidate meets the exact moment-based guarantees.
The input moment bound is the same one proved in the unweighted source
analysis; no additional sample-selection assumption remains. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r : ℕ} {Z : Fin 0→Type}

theorem directTwoCandidate_correct (hN : 0<N) (hR : 0<R) (k b : ℕ)
    (hk : 0<k) (hkb : k≤b) (hkr : k≤r)
    (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (δ : ℚ)
    (hδ0 : 0<δ) (hδ1 : δ<1) (C : ℝ) (hC : 0<C)
    (hmoment : ∀ a : Fin r,uniformMean (fun s : UnweightedSample Z (Fin N) (0+b)=>
        (totalMarkedCount (k:=k) T a s)^2)≤
       C*((R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k))^2) :
    ∃ w rows,directTwoCandidate T δ k b=some (w,rows) ∧
      (δ:ℝ)^2*r/C≤(coveredRows (twoRowCover T w) rows).card ∧
      (rows.card:ℝ)*((1-(δ:ℝ))*k)≤(coveredRows (twoRowCover T w) rows).card := by
  classical
  let J0 : ℝ := (twoJDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ)
  let K0 : ℝ := (twoKDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ)
  let μ : ℝ := (R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k)
  have hμ : 0<μ := by
    have hc : 0<((r-1).choose (k-1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k-1≤r-1)
    have hb : 0<(b.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkb
    unfold μ
    positivity
  have hr : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hJ0 : J0=(r:ℝ)*μ := twoInitialJ_value hN hk T
  have hj0 : 0<J0 := by rw [hJ0]; positivity
  have hK0 : K0=∑ a : Fin r,uniformMean (fun s : UnweightedSample Z (Fin N) (0+b)=>(totalMarkedCount (k:=k) T a s)^2) :=
    twoInitialK_mean hN hk T
  have hKcap : K0≤(r:ℝ)*(C*μ^2) := by
    rw [hK0]
    have hh := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin r)))=>hmoment a)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  have hk0 : 0<K0 := by
    rw [hK0]
    have hJ := twoInitialJ_mean (b:=b) hN hk T
    change J0=_ at hJ
    rw [hJ] at hj0
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hj0)
    unfold uniformMean at ha
    have ha' : (∑ s : UnweightedSample Z (Fin N) (0+b),totalMarkedCount (k:=k) T a s) ≠ 0 := by
      intro he
      rw [he,zero_div] at ha
      contradiction
    obtain ⟨s,_,hs⟩:=Finset.exists_ne_zero_of_sum_ne_zero ha'
    have hcard : 0<(Fintype.card (UnweightedSample Z (Fin N) (0+b)):ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
    apply Finset.sum_pos'
    · intro a _
      unfold uniformMean
      positivity
    · refine ⟨a,Finset.mem_univ _,?_⟩
      unfold uniformMean
      apply div_pos _ hcard
      apply Finset.sum_pos'
      · intro t _
        positivity
      · exact ⟨s,Finset.mem_univ _,sq_pos_of_ne_zero hs⟩
  have hcap : K0*(r:ℝ)≤C*J0^2 := by
    rw [hJ0]
    nlinarith [mul_le_mul_of_nonneg_right hKcap hr.le]
  let weight:=twoInitialWeight T k b
  have hweight : (weight:ℝ)=2*K0/J0 := by
    unfold weight
    rw [twoInitialWeight_eq]
    push_cast
    rfl
  obtain ⟨w,hw,hscore⟩:=selectedTwoSample_preserves hN T weight k b hk
  let rows:=selectRows (twoRowCover T w) ((1-δ)*k)
  refine ⟨w,rows,?_ ,?_⟩
  · simp [directTwoCandidate,weight,hw,rows]
  let s := completeTwoSample (Z:=Z) w (fun i : Fin 0=>Fin.elim0 i)
  let J:=∑ a : Fin r,totalMarkedCount (k:=k) T a s
  let K:=∑ a : Fin r,(totalMarkedCount (k:=k) T a s)^2
  have hscore0 : (twoScoreDP b k T (fun i : Fin 0=>Fin.elim0 i) weight:ℝ)=K0 := by
    unfold twoScoreDP
    push_cast
    change (weight:ℝ)*J0-K0=K0
    rw [hweight]
    field_simp
    norm_num
  rw [hscore0,hweight] at hscore
  have hK : 0≤K := by unfold K; positivity
  obtain ⟨hJ,hKbound⟩:=twoSelected_score_bound r J0 K0 J K C hr.le hj0 hk0 hK hcap hscore
  exact twoRowScan_coverage T w δ hδ0 hδ1 hk C hC hJ hKbound

end SharpSparseBases.Algorithm
