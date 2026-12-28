module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Finite counting, not an independence assumption: five separately
bounded bad sets in the same finite nonempty experiment cannot cover it.
Also the fair witness bits (9) and the sampling-without-replacement
ratio in (13). No assertion that the concrete bins meet these bounds
is made by the abstract lemmas. -/
@[expose] public section
namespace DoubleCritical.FiniteAvoidance

open scoped BigOperators
open Finset

theorem exists_avoiding_family {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (events : Finset I) (bad : I → Finset Ω)
    (bound : (∑ i ∈ events, (bad i).card) < Fintype.card Ω) :
    ∃ x : Ω, ∀ i ∈ events, x∉bad i := by
  classical
  let covered := events.biUnion bad
  have hc : covered.card ≤ ∑ i ∈ events, (bad i).card :=
    Finset.card_biUnion_le
  have hlt : covered.card < (Finset.univ : Finset Ω).card := by
    simpa using hc.trans_lt bound
  have hne : covered ≠ (Finset.univ : Finset Ω) :=
    fun e => hlt.ne (congrArg Finset.card e)
  by_contra hn
  have hall : (Finset.univ : Finset Ω) ⊆ covered := by
    intro x _
    by_contra hx
    apply hn
    refine ⟨x,?_⟩
    intro i hi hb
    exact hx (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)
  exact hne (Finset.Subset.antisymm (Finset.subset_univ _) hall)

theorem five_small_bad_sets {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (bad : Fin 5 → Finset Ω)
    (small : ∀ i, 16*(bad i).card ≤ Fintype.card Ω) :
    ∃ x : Ω, ∀ i, x∉bad i := by
  have hb (s : Finset (Fin 5)) :
      16 * (∑ i ∈ s, (bad i).card) ≤ s.card * Fintype.card Ω := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have hs := small i
      omega
  have hsum := hb Finset.univ
  simp at hsum
  have hp : 0<Fintype.card Ω := Fintype.card_pos
  have ht : (∑ i : Fin 5, (bad i).card) < Fintype.card Ω := by omega
  obtain ⟨x,hx⟩ := exists_avoiding_family (Finset.univ : Finset (Fin 5)) bad ht
  exact ⟨x,fun i => hx i (Finset.mem_univ _)⟩

abbrev BitWord (q : ℕ) := Fin q → Bool

/-- Failure in a list of q witnesses: some type occurs at most once.
Equivalently all but at most one entry equals a common bit. -/
def WitnessTypeBad {q : ℕ} (w : BitWord q) : Prop :=
  ∃ v : Bool, ((Finset.univ : Finset (Fin q)).filter (fun i => w i≠v)).card≤1

def exceptionalWord {q : ℕ} (a : Bool × Option (Fin q)) : BitWord q :=
  fun i => if a.2=some i then !a.1 else a.1

theorem witnessBad_has_exception_code {q : ℕ} {w : BitWord q}
    (h : WitnessTypeBad w) : ∃ a : Bool × Option (Fin q), exceptionalWord a=w := by
  classical
  obtain ⟨v,hv⟩ := h
  let S := (Finset.univ : Finset (Fin q)).filter (fun i => w i≠v)
  by_cases hn : S.Nonempty
  · obtain ⟨j,hj⟩ := hn
    refine ⟨(v,some j),?_⟩
    funext i
    by_cases e : i=j
    · subst i
      have diff : w j ≠ v := (Finset.mem_filter.mp hj).2
      have he : (!v)=w j := by cases v <;> cases hw : w j <;> simp_all
      change (if (some j : Option (Fin q)) = some j then (!v) else v) = w j
      have ht : (if (some j : Option (Fin q)) = some j then (!v) else v) = (!v) :=
        ite_eq_left rfl
      exact ht.trans he
    · have same : w i=v := by
        by_contra nd
        have mi : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd⟩
        exact e ((Finset.card_le_one.mp hv) i mi j hj)
      simpa [exceptionalWord,e,Ne.symm e] using same.symm
  · refine ⟨(v,none),?_⟩
    funext i
    have e : w i=v := by
      by_contra nd
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd⟩⟩
    simpa [exceptionalWord] using e.symm

/-- Numerator of the fair independent type failure for a witness list:
at most 2(q+1) assignments out of 2^q. The code counts both types and
both zero/one exceptions, without assuming disjointness. -/
noncomputable def witnessBadWords (q : ℕ) : Finset (BitWord q) := by
  classical
  exact Finset.univ.filter (fun w => WitnessTypeBad w)

theorem witness_bad_count (q : ℕ) :
    (witnessBadWords q).card ≤ 2*(q+1) := by
  classical
  unfold witnessBadWords
  let S := (Finset.univ : Finset (Bool × Option (Fin q))).image exceptionalWord
  have hsub : (Finset.univ : Finset (BitWord q)).filter (fun w => WitnessTypeBad w) ⊆ S := by
    intro w hw
    obtain ⟨a,ha⟩ := witnessBad_has_exception_code (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 2*(q+1) := by
      simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Bool × Option (Fin q)))) (f := exceptionalWord))

theorem bit_word_card (q : ℕ) : Fintype.card (BitWord q)=2^q := by
  simp [BitWord]

/-- Cross-multiplied without-replacement bound for all j, including
j>u (then the next numerator factor is zero). -/
theorem descending_ratio (u N j : ℕ) (hu : u≤N) :
    u.descFactorial j * N^j ≤ N.descFactorial j * u^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcross : (u-j)*N ≤ (N-j)*u := by
      by_cases h : j≤u
      · have hN : j≤N := h.trans hu
        have a : (u-j)*N+j*N = u*N := by rw [←Nat.add_mul,Nat.sub_add_cancel h]
        have b : (N-j)*u+j*u = N*u := by rw [←Nat.add_mul,Nat.sub_add_cancel hN]
        have c : j*u≤j*N := Nat.mul_le_mul_left j hu
        have d : u*N=N*u := Nat.mul_comm _ _
        omega
      · simp [Nat.sub_eq_zero_of_le (by omega : u≤j)]
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    calc
      _ = (u.descFactorial j * N^j)*((u-j)*N) := by ac_rfl
      _ ≤ (N.descFactorial j * u^j)*((N-j)*u) := Nat.mul_le_mul ih hcross
      _ = _ := by ac_rfl

/-- Precisely the cross-multiplication of
choose(u,j)/choose(N,j) ≤ (u/N)^j from §6.6 when denominators are positive.
The cross-multiplied statement also covers zero denominators without
invalid division. -/
theorem choose_ratio (u N j : ℕ) (hu : u≤N) :
    u.choose j * N^j ≤ N.choose j * u^j := by
  have h := descending_ratio u N j hu
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos j)

end DoubleCritical.FiniteAvoidance
