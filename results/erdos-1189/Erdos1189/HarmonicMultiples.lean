module
public import Erdos1189.ReciprocalExchange
public import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem harmonic_mono_nat {a b : ℕ} (h : a≤b) : harmonic a≤harmonic b := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _=>inv_nonneg.mpr (Nat.cast_nonneg (i+1))

/-- The ith ordered member of a positive distinct roster is at least i+1. -/
theorem orderEmb_positive_rank (S : Finset ℕ) (hpos : ∀ n∈S,0<n) (i : Fin S.card) :
    i.val+1≤S.orderEmbOfFin rfl i := by
  have allRanks : ∀ t (ht:t<S.card),t+1≤S.orderEmbOfFin rfl ⟨t,ht⟩ := by
    intro t
    induction t with
    | zero => intro ht; exact hpos _ (S.orderEmbOfFin_mem rfl ⟨0,ht⟩)
    | succ t ih =>
      intro ht
      have hprev : t<S.card := t.lt_succ_self.trans ht
      have h1 := ih hprev
      have h2 := (S.orderEmbOfFin rfl).strictMono (show (⟨t,hprev⟩:Fin S.card)<⟨t+1,ht⟩ from t.lt_succ_self)
      omega
  exact allRanks i.val i.isLt

theorem reciprocalWeight_le_harmonic (S : Finset ℕ) (hpos : ∀ n∈S,0<n) :
    reciprocalWeight S≤harmonic S.card := by
  calc
    reciprocalWeight S = ∑ i : Fin S.card, ((S.orderEmbOfFin rfl i):ℚ)⁻¹ := reciprocalWeight_ordered S
    _ ≤ ∑ i : Fin S.card, ((i.val+1:ℕ):ℚ)⁻¹ := by
      exact Finset.sum_le_sum fun i _=>reciprocal_antitone (Nat.succ_pos _) (orderEmb_positive_rank S hpos i)
    _ = harmonic S.card := Fin.sum_univ_eq_sum_range (fun j:ℕ=>((j+1:ℕ):ℚ)⁻¹) S.card

/-- The actual positive distinct multiples of q in S have total weight at
most H(m)/q when |S|≤m. No enumeration of abstract replacement rows. -/
theorem reciprocalWeight_multiples (S : Finset ℕ) (q m : ℕ) (_hq:0<q)
    (hpos : ∀ n∈S,0<n) (hd : ∀ n∈S,q∣n) (hc:S.card≤m) :
    reciprocalWeight S≤(q:ℚ)⁻¹*harmonic m := by
  classical
  let T := S.image (fun n=>n/q)
  have hInj : Set.InjOn (fun n:ℕ=>n/q) S := by
    intro a ha b hb hab
    have h' := congrArg (fun n:ℕ=>n*q) hab
    simpa only [Nat.div_mul_cancel (hd a ha),Nat.div_mul_cancel (hd b hb)] using h'
  have hCard : T.card=S.card := Finset.card_image_of_injOn hInj
  have hT : ∀ n∈T,0<n := by
    intro n hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
    have he := Nat.div_mul_cancel (hd a ha)
    by_contra hn'
    have hz : a/q=0 := Nat.eq_zero_of_not_pos hn'
    rw [hz,Nat.zero_mul] at he
    exact (Nat.ne_of_gt (hpos a ha)) he.symm
  have hWeight : reciprocalWeight S=(q:ℚ)⁻¹*reciprocalWeight T := by
    unfold reciprocalWeight
    rw [Finset.mul_sum,Finset.sum_image hInj]
    apply Finset.sum_congr rfl
    intro n hn
    have he := Nat.div_mul_cancel (hd n hn)
    calc
      (n:ℚ)⁻¹ = (((n/q:ℕ):ℚ)*(q:ℚ))⁻¹ := by rw [←Nat.cast_mul,he]
      _ = _ := by rw [mul_inv_rev]
  rw [hWeight]
  exact mul_le_mul_of_nonneg_left ((reciprocalWeight_le_harmonic T hT).trans (harmonic_mono_nat (hCard ▸ hc))) (inv_nonneg.mpr (Nat.cast_nonneg _))

end Erdos1189
