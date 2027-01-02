module
public import Erdos1189.SmallReservation
public import Erdos1189.CodeWordCount
public import Erdos1189.FiniteProductMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

theorem uniformDigitMass_nonneg {A:Type*} [DecidableEq A] (S:Finset A) (x:A) :
    0≤uniformDigitMass S x := by
  unfold uniformDigitMass
  split <;> positivity

theorem uniformDigitMass_total {A:Type*} [Fintype A] [DecidableEq A]
    (S:Finset A) (hS:0<S.card) : ∑ x:A,uniformDigitMass S x=1 := by
  unfold uniformDigitMass
  rw [Finset.sum_ite_mem_eq]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have h:(S.card:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hS)
  field_simp

/-- Conditional distribution at any unrestricted small prime, with the
actual reservation removed. This is the 8h/P factor in the moment. -/
theorem uniform_unrestricted_bound {A:Type*} [DecidableEq A]
    {P h n:ℕ} (S R:Finset A) (hh:0<h) (hn:0<n) (hP:16*h*n≤P)
    (hS:P≤4*h*S.card) (hR:R.card≤2) (x:A) :
    uniformDigitMass (S\R) x ≤ 8*(h:ℝ)/(P:ℝ) := by
  have hpos:=reserve_unrestricted_capacity S R hh hn hP hS hR
  have hPP:0<P:=by
    have hp:0<16*h*n:=Nat.mul_pos (Nat.mul_pos (by decide) hh) hn
    omega
  have hs:=Finset.le_card_sdiff R S
  have hle:(P:ℝ)≤4*(h:ℝ)*S.card:=by exact_mod_cast hS
  have hsN:S.card≤(S\R).card+R.card:=by omega
  have hsub:(S.card:ℝ)≤(S\R).card+R.card:=by exact_mod_cast hsN
  have hr:(R.card:ℝ)≤2:=by exact_mod_cast hR
  have hc:2≤((S\R).card:ℝ):=by exact_mod_cast (show 2≤(S\R).card by omega)
  have hhR:0<(h:ℝ):=by exact_mod_cast hh
  have hb:(P:ℝ)≤8*(h:ℝ)*(S\R).card:=by
    calc
      _ ≤ 4*(h:ℝ)*S.card := hle
      _ ≤ 4*(h:ℝ)*((S\R).card+R.card) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 4*(h:ℝ)*((S\R).card+2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hhR.le (sub_nonneg.mpr hc)]
  unfold uniformDigitMass
  split
  · apply (div_le_div_iff₀ (by positivity : 0<((S\R).card:ℝ))
        (by exact_mod_cast hPP : 0<(P:ℝ))).2
    simpa only [one_mul] using hb
  · positivity

/-- Actual sample alphabet of a bin: a singleton if no prime is
restricted, or all surviving words in the genuine bijective case.
Every reservation is an actual subset of the restricted survivors;
the conditional distribution always has positive alphabet. -/
theorem small_bin_sample {W Q:Type*} [Fintype W] [DecidableEq W]
    [Fintype Q] [DecidableEq Q] {P:Q → ℕ} (S:∀ q:Q,W → Finset (Fin (P q)))
    (h n:ℕ) (hh:0<h) (hn:0<n) (hQ:Fintype.card Q=n)
    (hP:∀ q,16*h*n≤P q) (hS:∀ q w,0<(S q w).card)
    (hcase:(∃ w,∀ q,¬(4*h*(S q w).card<P q)) ∨
      ∃ e:W≃Q,∀ w q,(4*h*(S q w).card<P q)↔e w=q) :
    ∃ (T:Finset W) (t:Q → Option (↥T)) (R:∀ q:Q,Finset (Fin (P q))),
      T.Nonempty ∧
      (∀ q w,t q=some w ↔ 4*h*(S q w.val).card<P q) ∧
      (∀ q,t q=none → R q=∅) ∧
      (∀ q w,t q=some w → Fintype.card (↥T)=n ∧
        R q⊆S q w.val ∧ (R q).card=min 2 (S q w.val).card) ∧
      (∀ q w,2*n≤(S q w.val\R q).card ∨ t q=some w) ∧
      (∀ q w,(reservedAlphabet (t q) (R q) (fun u:↥T=>S q u.val) w).Nonempty) := by
  classical
  rcases hcase with ⟨w,hfree⟩|⟨e,he⟩
  · refine ⟨{w},(fun _=>none),(fun _=>∅),⟨w,by simp⟩,?_,?_,?_,?_,?_⟩
    · intro q u
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      simp [hu,hfree q]
    · simp
    · simp
    · intro q u
      left
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      apply reserve_unrestricted_capacity _ _ hh hn (hP q)
      · rw [hu]
        exact Nat.le_of_not_gt (hfree q)
      · simp
    · intro q u
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      simpa [reservedAlphabet,hu] using Finset.card_pos.mp (hS q w)
  · let T:Finset W:=Finset.univ
    let v:Q → ↥T:=fun q=>⟨e.symm q,Finset.mem_univ _⟩
    have hv (q:Q):∃ R⊆S q (v q).val,R.card=min 2 (S q (v q).val).card :=
      reserve_subset_one_or_two _ (hS q _)
    choose R hsub hcard using hv
    have hrc (q:Q):(R q).card≤2:=by rw [hcard];exact min_le_left _ _
    refine ⟨T,(fun q=>some (v q)),R,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨q⟩:=Fintype.card_pos_iff.mp (by rw [hQ];exact hn)
      exact ⟨e.symm q,Finset.mem_univ _⟩
    · intro q w
      rw [he]
      constructor
      · intro ht
        have hval:=congrArg Subtype.val (Option.some.inj ht)
        exact (congrArg e hval).symm.trans (e.apply_symm_apply q)
      · intro hw
        exact congrArg some (Subtype.ext (by
          change e.symm q=w.val
          exact (e.symm_apply_eq).2 hw.symm))
    · simp
    · intro q w hw
      have hval:=congrArg Subtype.val (Option.some.inj hw)
      refine ⟨?_,?_,?_⟩
      · rw [Fintype.card_coe]
        simpa [T] using (Fintype.card_congr e).trans hQ
      · rw [←hval]
        exact hsub q
      · rw [←hval]
        exact hcard q
    · intro q w
      by_cases hw:some (v q)=some w
      · exact Or.inr hw
      · left
        apply reserve_unrestricted_capacity _ _ hh hn (hP q) _ (hrc q)
        apply Nat.le_of_not_gt
        intro hr
        apply hw
        exact congrArg some (Subtype.ext (by
          change e.symm q=w.val
          exact (e.symm_apply_eq).2 ((he w.val q).mp hr).symm))
    · intro q w
      by_cases hw:some (v q)=some w
      · rw [reservedAlphabet,ite_eq_left hw]
        apply Finset.card_pos.mp
        rw [hcard]
        exact Nat.lt_min.mpr ⟨by decide,hS q _⟩
      · rw [reservedAlphabet,ite_eq_right hw]
        apply Finset.card_pos.mp
        have hr:¬4*h*(S q w.val).card<P q:=by
          intro hR
          apply hw
          exact congrArg some (Subtype.ext (by
            change e.symm q=w.val
            exact (e.symm_apply_eq).2 ((he w.val q).mp hR).symm))
        have hb:=reserve_unrestricted_capacity (S q w.val) (R q) hh hn (hP q)
          (Nat.le_of_not_gt hr) (hrc q)
        omega

end Erdos1189
