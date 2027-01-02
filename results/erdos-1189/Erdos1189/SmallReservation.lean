module
public import Erdos1189.CodeRestriction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- If a restricting word has one survivor, keep it. Otherwise choose
exactly two actual surviving symbols. -/
theorem reserve_subset_one_or_two {A:Type*} [DecidableEq A] (S:Finset A)
    (_hS:0<S.card) : ∃ R⊆S,R.card=min 2 S.card := by
  exact Finset.exists_subset_card_eq (min_le_right _ _)

/-- The paper's alphabet estimate at an unrestricted small prime.
The exact nonrestriction criterion is P ≤ 4 h times survivor count;
P ≥ 16 h n is the eventual bin-size hypothesis proved arithmetically. -/
theorem reserve_unrestricted_capacity {P h n:ℕ} {A:Type*} [DecidableEq A]
    (S R:Finset A) (hh:0<h) (hn:0<n) (hP:16*h*n≤P)
    (hS:P≤4*h*S.card) (hR:R.card≤2) :
    2*n≤(S\R).card := by
  have hmul : (4*h)*(4*n)≤(4*h)*S.card := by
    calc
      _ = 16*h*n := by ring
      _ ≤ P := hP
      _ ≤ _ := hS
  have hcard:=Nat.le_of_mul_le_mul_left hmul (by omega:0<4*h)
  have hsub:=Finset.le_card_sdiff R S
  omega

/-- Conditional marginal of the exact uniform draw from a finite
alphabet, defined as zero off that alphabet. -/
noncomputable def uniformDigitMass {A:Type*} [DecidableEq A] (S:Finset A) (x:A) : ℝ :=
  if x∈S then 1/(S.card:ℝ) else 0

/-- The restricted word draws from the reserved set; every other word
draws uniformly from the survivors with the reservation removed. -/
def reservedAlphabet {W A:Type*} [DecidableEq W] [DecidableEq A]
    (t:Option W) (R:Finset A) (S:W → Finset A) (w:W) : Finset A :=
  if t=some w then R else S w\R

noncomputable def reservationMarginal {W A:Type*} [Fintype W]
    [DecidableEq W] [DecidableEq A]
    (t:Option W) (R:Finset A) (S:W → Finset A) (x:A) : ℝ :=
  (∑ w:W,uniformDigitMass (reservedAlphabet t R S w) x)/(Fintype.card W:ℝ)

/-- Exactly the per-prime marginal bounds from the manuscript, allowing
a singleton code sample when there is an unrestricted codeword. For
the bijective case the uniform code word has cardinality n. -/
theorem reservationMarginal_bound {W A:Type*} [Fintype W] [Nonempty W]
    [DecidableEq W] [DecidableEq A]
    (t:Option W) (R:Finset A) (S:W → Finset A) (n:ℕ) (hn:0<n)
    (hEmpty:t=none  →  R=∅)
    (hCount:∀ w,t=some w  →  Fintype.card W=n)
    (hReserved:∀ w,t=some w  →  0<R.card ∧ R.card≤2)
    (hFree:∀ w,t≠some w  →  2*n≤(S w\R).card)
    (x:A) :
    reservationMarginal t R S x≤1/(n:ℝ) ∧
      (¬(R.card=1 ∧ x∈R)  →  reservationMarginal t R S x≤1/(2*(n:ℝ))) := by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hc:0<(Fintype.card W:ℝ):=by exact_mod_cast (Fintype.card_pos:0<Fintype.card W)
  have hhalf:1/(2*(n:ℝ))≤1/(n:ℝ):=
    one_div_le_one_div_of_le hnR (by linarith)
  by_cases hx:x∈R
  · cases t with
    | none =>
      rw [hEmpty rfl] at hx
      exact False.elim (Finset.notMem_empty _ hx)
    | some t =>
      have hR:=hReserved t rfl
      have hpos:0<(R.card:ℝ):=by exact_mod_cast hR.1
      have hN:=hCount t rfl
      have hs : (∑ w:W,uniformDigitMass (reservedAlphabet (some t) R S w) x)=
          1/(R.card:ℝ) := by
        rw [Finset.sum_eq_single t]
        · simp [reservedAlphabet,uniformDigitMass,hx]
        · intro w _ hw
          have he:some t≠some w:=fun e=>hw (Option.some.inj e).symm
          simp [reservedAlphabet,uniformDigitMass,he,hx]
        · intro ht;exact False.elim (ht (Finset.mem_univ t))
      unfold reservationMarginal
      rw [hs,hN]
      have h1:1/(R.card:ℝ)≤1:=(div_le_iff₀ hpos).2 (by
        have hr:1≤(R.card:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt hR.1)
        simpa using hr)
      refine ⟨div_le_div_of_nonneg_right h1 hnR.le,?_⟩
      intro hnot
      have htwo:2≤R.card:=by
        by_contra h
        exact hnot ⟨by omega,hx⟩
      have htwoR:2≤(R.card:ℝ):=by exact_mod_cast htwo
      calc
        (1/(R.card:ℝ))/(n:ℝ) ≤ (1/2)/(n:ℝ) :=
          div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) htwoR) hnR.le
        _ = 1/(2*(n:ℝ)) := by ring
  · have hlocal (w:W) : uniformDigitMass (reservedAlphabet t R S w) x≤
        1/(2*(n:ℝ)):=by
      by_cases ht:t=some w
      · simp only [reservedAlphabet,ite_eq_left ht,uniformDigitMass,ite_eq_right hx]
        positivity
      · by_cases hm:x∈S w\R
        · have hb:2*(n:ℝ)≤((S w\R).card:ℝ):=by exact_mod_cast hFree w ht
          simp only [reservedAlphabet,ite_eq_right ht,uniformDigitMass,ite_eq_left hm]
          exact one_div_le_one_div_of_le (by positivity) hb
        · simp only [reservedAlphabet,ite_eq_right ht,uniformDigitMass,ite_eq_right hm]
          positivity
    have hs : (∑ w:W,uniformDigitMass (reservedAlphabet t R S w) x)≤
        ∑ _w:W,1/(2*(n:ℝ)) :=Finset.sum_le_sum (fun w _=>hlocal w)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    have hprob : reservationMarginal t R S x≤1/(2*(n:ℝ)) := by
      unfold reservationMarginal
      apply (div_le_iff₀ hc).2
      simpa only [mul_comm] using hs
    exact ⟨hprob.trans hhalf,fun _=>hprob⟩

end Erdos1189
