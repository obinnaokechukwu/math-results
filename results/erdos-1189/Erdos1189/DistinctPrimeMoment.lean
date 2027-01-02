module
public import Erdos1189.FiniteProductMass
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- One factor for each distinct prime occurring among the remaining
slots, except the primes already charged. -/
noncomputable def distinctPrimeMass {Q:Type*} [DecidableEq Q] (w:Q → ℝ)
    (seen:Finset Q) {n:ℕ} (f:Fin n → Q) : ℝ :=
  ∏ q∈(Finset.univ.image f)\seen,w q

theorem distinctPrimeMass_cons {Q:Type*} [DecidableEq Q] (w:Q → ℝ)
    (seen:Finset Q) (q:Q) {n:ℕ} (f:Fin n → Q) :
    distinctPrimeMass w seen (Fin.cons q f) =
      (if q∈seen then 1 else w q)*distinctPrimeMass w (insert q seen) f := by
  have hi : Finset.univ.image (Fin.cons q f) = insert q (Finset.univ.image f) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hz
      refine Fin.cases ?_ (fun j=>?_) i hi
      · intro h
        exact Finset.mem_insert.mpr (Or.inl h.symm)
      · intro h
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩))
    · intro hz
      rcases Finset.mem_insert.mp hz with hz|hz
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,hz.symm⟩
      · obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,hj⟩
  unfold distinctPrimeMass
  rw [hi]
  by_cases h:q∈seen
  · have hs : (insert q (Finset.univ.image f))\seen =
        (Finset.univ.image f)\insert q seen := by
      rw [Finset.insert_eq_of_mem h]
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      constructor
      · refine fun hz=>⟨?_,hz.2⟩
        exact hz.1.resolve_left (fun e=>hz.2 (e ▸ h))
      · exact fun hz=>⟨Or.inr hz.1,hz.2⟩
    rw [hs,ite_eq_left h,one_mul]
  · have hs : (insert q (Finset.univ.image f))\seen =
        insert q ((Finset.univ.image f)\insert q seen) := by
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      by_cases he:z=q
      · subst z
        simp [h]
      · simp [he]
    have hn:q∉(Finset.univ.image f)\insert q seen := by simp
    rw [hs,Finset.prod_insert hn,ite_eq_right h]

/-- Sequential counting is equivalent to partitioning slots by equality
of their primes. Each already encountered prime costs one and there
are at most D such choices. A new prime costs its weight only once. -/
theorem distinctPrimeMoment_bound {Q:Type*} [Fintype Q] [DecidableEq Q]
    (w:Q → ℝ) (hw:∀ q,0≤w q) (D:ℕ) (n:ℕ) (seen:Finset Q)
    (hD:seen.card+n≤D) :
    (∑ f:Fin n → Q,distinctPrimeMass w seen f)≤
      ((D:ℝ)+∑ q,w q)^n := by
  let C : ℝ := (D:ℝ)+∑ q,w q
  have hC:0≤C:=by
    unfold C
    exact add_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg (fun q _=>hw q))
  change (∑ f:Fin n → Q,distinctPrimeMass w seen f)≤C^n
  induction n generalizing seen with
  | zero =>
    have hs (f:Fin 0 → Q):distinctPrimeMass w seen f=1 := by
      simp [distinctPrimeMass]
    simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_unique,nsmul_eq_mul,
      Nat.cast_one,one_mul,pow_zero,le_refl]
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1)=>Q)
    have hsum : (∑ f:Fin (n+1) → Q,distinctPrimeMass w seen f)=
        ∑ q:Q,(if q∈seen then 1 else w q)*
          (∑ f:Fin n → Q,distinctPrimeMass w (insert q seen) f) := by
      rw [←E.sum_comp (fun f=>distinctPrimeMass w seen f),Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact distinctPrimeMass_cons w seen q f
    have hrow (q:Q): 0≤(if q∈seen then 1 else w q) := by
      split
      · norm_num
      · exact hw q
    have hc : (∑ q:Q,if q∈seen then 1 else w q)≤C := by
      calc
        _ ≤ ∑ q:Q,((if q∈seen then (1:ℝ) else 0)+w q) := by
          apply Finset.sum_le_sum
          intro q _
          by_cases h:q∈seen <;> simp [h,hw q]
        _ = (seen.card:ℝ)+∑ q,w q := by
          rw [Finset.sum_add_distrib,Finset.sum_ite_mem_eq]
          simp
        _ ≤ C := by
          have hd:(seen.card:ℝ)≤(D:ℝ):=by exact_mod_cast (show seen.card≤D by omega)
          dsimp [C]
          linarith
    rw [hsum,pow_succ']
    calc
      _ ≤ ∑ q:Q,(if q∈seen then 1 else w q)*C^n := by
        apply Finset.sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_left _ (hrow q)
        exact ih (insert q seen) (by have := Finset.card_insert_le q seen;omega)
      _ = (∑ q:Q,if q∈seen then 1 else w q)*C^n := (Finset.sum_mul _ _ _).symm
      _ ≤ C*C^n := mul_le_mul_of_nonneg_right hc (pow_nonneg hC _)

end Erdos1189
