module
public import Erdos1189.TightCutoffWitness
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Every prime power in a cutoff lcm is literally below the cutoff. -/
theorem cutoffPeriod_primePow_dvd_iff {X p j : ℕ} (hp:p.Prime) (hj:0<j) :
    p^j∣cutoffPeriod X ↔ p^j≤X := by
  constructor
  · intro h
    obtain ⟨n,hn,hd⟩:=primePow_dvd_period_find (Finset.Icc 2 X) (fun _ hn=>(Finset.mem_Icc.mp hn).1) hp hj h
    exact (Nat.le_of_dvd (by have h2:2≤n:=(Finset.mem_Icc.mp hn).1;omega) hd).trans (Finset.mem_Icc.mp hn).2
  · intro h
    exact dvd_cutoffPeriod (pow_pos hp.pos _) h

theorem cutoffPeriod_primeFactors (X : ℕ) : (cutoffPeriod X).primeFactors=Nat.primesLE X := by
  ext p
  constructor
  · intro h
    have hp:=Nat.prime_of_mem_primeFactors h
    exact Nat.mem_primesLE.mpr ⟨prime_dvd_cutoffPeriod_le hp (Nat.dvd_of_mem_primeFactors h),hp⟩
  · intro h
    obtain ⟨hpX,hp⟩:=Nat.mem_primesLE.mp h
    exact hp.mem_primeFactors (dvd_cutoffPeriod hp.pos hpX) (Nat.ne_of_gt (cutoffPeriod_pos X))

theorem cutoffPeriod_factorization_bound (X p : ℕ) (hp:p.Prime) :
    (cutoffPeriod X).factorization p≤Nat.log 2 X := by
  by_cases he:(cutoffPeriod X).factorization p=0
  · simp [he]
  · have hE : 0<(cutoffPeriod X).factorization p:=Nat.pos_of_ne_zero he
    have hpow : p^(cutoffPeriod X).factorization p≤X :=
      (cutoffPeriod_primePow_dvd_iff hp hE).mp ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (cutoffPeriod_pos X))).mpr (le_refl _))
    exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans hpow)

/-- All higher powers use base p≤√X. -/
theorem cutoffPeriod_higher_base {X p : ℕ} (hp:p.Prime)
    (he:2≤(cutoffPeriod X).factorization p) : p≤Nat.sqrt X := by
  apply Nat.le_sqrt'.mpr
  exact (cutoffPeriod_primePow_dvd_iff hp (by decide:0<2)).mp
    ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (cutoffPeriod_pos X))).mpr he)

/-- Exact first-power budget and a crude sufficient higher-power error.
There are at most √X different higher bases, each at most √X, each with
at most log₂ X exponents. -/
theorem cutoffPeriod_cost_bounds (X : ℕ) :
    (∑ p∈Nat.primesLE X,(p-1))≤primePowerCost (cutoffPeriod X) ∧
    primePowerCost (cutoffPeriod X)≤(∑ p∈Nat.primesLE X,(p-1))+X*Nat.log 2 X := by
  let N:=cutoffPeriod X
  have hF : N.factorization.support=Nat.primesLE X := by rw [Nat.support_factorization,cutoffPeriod_primeFactors]
  have hPos : ∀ p∈Nat.primesLE X,1≤N.factorization p := by
    intro p hp
    have hmem : p∈N.factorization.support:=hF.symm ▸ hp
    have hn:=Finsupp.mem_support_iff.mp hmem
    omega
  have hEq : primePowerCost N=(∑ p∈Nat.primesLE X,(p-1))+
      ∑ p∈Nat.primesLE X,(N.factorization p-1)*(p-1) := by
    unfold primePowerCost
    rw [hF,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have he : N.factorization p=1+(N.factorization p-1):=by have h:=hPos p hp;omega
    conv_lhs => rw [he,Nat.add_mul,Nat.one_mul]
  constructor
  · change (∑ p∈Nat.primesLE X,(p-1))≤primePowerCost N
    rw [hEq]
    exact Nat.le_add_right _ _
  · have hRest : (∑ p∈Nat.primesLE X,(N.factorization p-1)*(p-1))≤X*Nat.log 2 X := by
      let P:=(Nat.primesLE X).filter (fun p=>2≤N.factorization p)
      have hS : P⊆Finset.Icc 1 (Nat.sqrt X) := by
        intro p hp
        obtain ⟨hpP,hpE⟩:=Finset.mem_filter.mp hp
        have hpp: p.Prime:=(Nat.mem_primesLE.mp hpP).2
        exact Finset.mem_Icc.mpr ⟨hpp.pos,cutoffPeriod_higher_base hpp hpE⟩
      have hC : P.card≤Nat.sqrt X := by
        have h:=Finset.card_le_card hS
        rw [Nat.card_Icc] at h
        omega
      have hSame : (∑ p∈Nat.primesLE X,(N.factorization p-1)*(p-1))=
          ∑ p∈P,(N.factorization p-1)*(p-1) := by
        rw [←Finset.sum_filter_add_sum_filter_not (Nat.primesLE X) (fun p=>2≤N.factorization p) (fun p=>(N.factorization p-1)*(p-1))]
        have h0 : (∑ p∈(Nat.primesLE X).filter (fun p=>¬2≤N.factorization p),(N.factorization p-1)*(p-1))=0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hpE:¬2≤N.factorization p:=(Finset.mem_filter.mp hp).2
          have hz : N.factorization p-1=0:=by omega
          simp [hz]
        rw [h0,add_zero]
      rw [hSame]
      calc
        _ ≤ P.card*(Nat.sqrt X*Nat.log 2 X) := by
          change (∑ p∈P,(N.factorization p-1)*(p-1))≤P.card • (Nat.sqrt X*Nat.log 2 X)
          apply Finset.sum_le_card_nsmul
          intro p hp
          obtain ⟨hpP,hpE⟩:=Finset.mem_filter.mp hp
          have hp' := (Nat.mem_primesLE.mp hpP).2
          rw [Nat.mul_comm (N.factorization p-1)]
          exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (cutoffPeriod_higher_base hp' hpE))
            ((Nat.sub_le _ _).trans (cutoffPeriod_factorization_bound X p hp'))
        _ ≤ Nat.sqrt X*(Nat.sqrt X*Nat.log 2 X) := Nat.mul_le_mul_right _ hC
        _ = (Nat.sqrt X)^2*Nat.log 2 X := by rw [pow_two,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sqrt_le' X)
    change primePowerCost N≤_
    rw [hEq]
    exact Nat.add_le_add_left hRest _

end Erdos1189
