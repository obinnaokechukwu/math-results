module
public import Erdos1189.AreaStartupMultiplier
public import Erdos1189.AreaBinomialLower
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset

theorem primeOrderMultiplier_card_ge_one {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m) :
    1≤(primeOrderMultiplier p i).divisors.card :=
  card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (primeOrderMultiplier_pos p hp i).ne'⟩

theorem primeOrderMultiplier_card_ge_two {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m)
    (ha:2≠p i) (hc:0<primeOrderCount p i.val 2) :
    2≤(primeOrderMultiplier p i).divisors.card := by
  let M:=primeOrderMultiplier p i
  have hM:0<M:=primeOrderMultiplier_pos p hp i
  have hF:M.factorization 2=primeOrderCount p i.val 2:=by
    unfold M
    rw [primeOrderMultiplier_factorization p hp,ite_eq_right ha]
  have hd:2∣M:=Nat.dvd_of_factorization_pos (by rw [hF];omega)
  have hh:({1,2}:Finset ℕ)⊆M.divisors:=by
    intro d hd'
    simp only [mem_insert,mem_singleton] at hd'
    rcases hd' with rfl|rfl
    · exact Nat.one_mem_divisors.mpr hM.ne'
    · exact Nat.mem_divisors.mpr ⟨hd,hM.ne'⟩
  have h:=card_le_card hh
  norm_num at h
  exact h

/-- Every actual pool has enough distinct moduli, including the
startup and padding rows. The greedy pools contain at least k choices
because (b+1)^2≥k. -/
theorem areaStartupPoolBound {b r k:ℕ} (hb:0<b) (hb2:k≤(b+1)^2)
    (U:Finset AreaSegment)
    (hCost:(∑ i:Fin (b+(b+(U.card+r))),(areaStartupSequence b U r i-1))≤k) :
    ∀ i,areaStartupSequence b U r i-1≤
      (primeOrderMultiplier (areaStartupSequence b U r) i).divisors.card := by
  let p:=areaStartupSequence b U r
  have hp:=areaStartupSequence_prime b U r
  intro i
  refine Fin.addCases (fun j=>?_ ) (fun j=>?_ ) i
  · have he:p (Fin.castAdd (b+(U.card+r)) j)=2:=by simp [p,areaStartupSequence,primeConcat]
    change p (Fin.castAdd (b+(U.card+r)) j)-1≤_
    rw [he]
    exact primeOrderMultiplier_card_ge_one p hp _
  · refine Fin.addCases (fun x=>?_ ) (fun x=>?_ ) j
    · let t:Fin (b+(b+(U.card+r))):=Fin.natAdd b (Fin.castAdd (U.card+r) x)
      have he:p t=3:=by simp [p,t,areaStartupSequence,primeConcat]
      change p t-1≤_
      rw [he]
      have h2:primeOrderCount p t.val 2=b:=by
        unfold p t areaStartupSequence
        simp only [Fin.val_natAdd,Fin.val_castAdd,primeOrderCount_concat,Nat.add_sub_cancel_left]
        rw [primeOrderCount_full_const b _ 2 2 (by omega)]
        simp only [ite_true]
        have h0 (n:ℕ) : primeOrderCount (fun _:Fin b=>3) n 2=0 := by
          unfold primeOrderCount primeOrderPrefix
          simp
        rw [h0]
        have hh:x.val-b=0:=Nat.sub_eq_zero_of_le x.isLt.le
        simp only [hh,Nat.zero_sub,primeOrderCount_eq_zero_prefix,add_zero]
      exact primeOrderMultiplier_card_ge_two p hp t (by rw [he];decide) (by rw [h2];exact hb)
    · refine Fin.addCases (fun y=>?_ ) (fun y=>?_ ) x
      · let t:=areaStartupGreedyIndex (b:=b) (r:=r) y
        have hpool:=areaStartupGreedy_multiplier_card (r:=r) hb U y
        have hsingle:p t-1≤k:=
          (single_le_sum (f:=fun i=>p i-1) (fun _ _=>Nat.zero_le _) (mem_univ t)).trans hCost
        exact hsingle.trans (hb2.trans hpool)
      · let t:Fin (b+(b+(U.card+r))):=Fin.natAdd b (Fin.natAdd b (Fin.natAdd U.card y))
        have he:p t=2:=by simp [p,t,areaStartupSequence,primeConcat]
        change p t-1≤_
        rw [he]
        exact primeOrderMultiplier_card_ge_one p hp _

end Erdos1189
