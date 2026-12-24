module
public import TuranConvex.FiniteSpanBilinearOrthogonalProjection
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open scoped BigOperators

namespace TuranConvex

/-- Exact orthogonal strata of a nested sequence of finite spans.
Each positive stratum lies in its own span and is orthogonal to all
previous generators. The sum reconstructs an element in the terminal span. -/
public theorem nested_finite_span_bilinear_strata
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)
    (hAniso : ∀ u : V, u ≠ 0 → B u u ≠ 0)
    (s : ℕ → Finset V)
    (hMono : Monotone (fun n => Submodule.span F (↑(s n) : Set V)))
    (r : ℕ) (x : V) (hx : x ∈ Submodule.span F (↑(s r) : Set V)) :
    ∃ y p : ℕ → V,
      (∀ n, y n ∈ Submodule.span F (↑(s n) : Set V)) ∧
      (∀ n, ∀ v∈Submodule.span F (↑(s n) : Set V), B (x-y n) v=0) ∧
      y r=x ∧
      (∀ n, (∑ i ∈ Finset.range (n+1), p i)=y n) ∧
      (∀ n, p n ∈ Submodule.span F (↑(s n) : Set V)) ∧
      (∀ n, ∀ v ∈ Submodule.span F (↑(s n) : Set V), B (p (n+1)) v=0) ∧
      (∀ i j, i<j → B (p j) (p i)=0) ∧
      (∑ i ∈ Finset.range (r+1), p i)=x := by
  classical
  let S (n : ℕ) := Submodule.span F (↑(s n) : Set V)
  choose y hy hyorth using fun n => finite_span_bilinear_orthogonal_projection B hAniso (s n) x
  let p (n : ℕ) : V := match n with
    | 0 => y 0
    | n+1 => y (n+1)-y n
  have hp (n : ℕ) : p n ∈ S n := by
    cases n with
    | zero => exact hy 0
    | succ n => exact (S (n+1)).sub_mem (hy (n+1)) (hMono (Nat.le_succ n) (hy n))
  have hpOrth (n : ℕ) (v : V) (hv : v ∈ S n) : B (p (n+1)) v=0 := by
    have hEq : p (n+1) = (x-y n)-(x-y (n+1)) := by
      change y (n+1)-y n = (x-y n)-(x-y (n+1))
      abel
    have hMap : B (p (n+1))=B (x-y n)-B (x-y (n+1)) := by rw [hEq,map_sub]
    calc
      _ = B (x-y n) v-B (x-y (n+1)) v := by rw [hMap]; rfl
      _ = _ := by rw [hyorth n v hv,hyorth (n+1) v (hMono (Nat.le_succ n) hv),sub_self]
  have hpair (i j : ℕ) (hij : i<j) : B (p j) (p i)=0 := by
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero i hij)
    | succ j => exact hpOrth j (p i) (hMono (Nat.le_of_lt_succ hij) (hp i))
  have hyR : y r = x := by
    by_contra hne
    have hmem : x-y r ∈ S r := (S r).sub_mem hx (hy r)
    have hzero := hyorth r (x-y r) hmem
    exact (hAniso _ (sub_ne_zero.mpr (Ne.symm hne))) hzero
  have hsum (n : ℕ) : (∑ i ∈ Finset.range (n+1), p i)=y n := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change y n+(y (n+1)-y n)=y (n+1)
      abel
  exact ⟨y,p,hy,hyorth,hyR,hsum,hp,hpOrth,hpair,(hsum r).trans hyR⟩

end TuranConvex
