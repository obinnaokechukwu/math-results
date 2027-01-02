module
public import Erdos1189.AreaOrderPoolGeometry
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

noncomputable def primeOrderDigit {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) : Digit (primeOrderPeriod p) :=
  ⟨(p i,primeOrderCount p i.val (p i)+1),by
    apply (mem_digitLocations _ _ _).mpr
    have hcount := primeOrderCount_mono p (show i.val+1≤m from i.isLt) (p i)
    rw [primeOrderCount_succ,ite_eq_left rfl] at hcount
    have hN := primeOrderPeriod_factorization p hp (p i)
    have hL:primeOrderCount p i.val (p i)+1≤(primeOrderPeriod p).factorization (p i):=by
      rw [hN]
      exact hcount.trans (Nat.le_add_right _ _)
    exact ⟨by
      change p i∈(primeOrderPeriod p).factorization.support
      exact Finsupp.mem_support_iff.mpr (by omega),by omega,hL⟩⟩

theorem primeOrderDigit_injective {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) :
    Function.Injective (primeOrderDigit p hp) := by
  intro i j he
  have hP:p i=p j:=congrArg (fun d:Digit (primeOrderPeriod p)=>d.val.1) he
  have hL:primeOrderCount p i.val (p i)+1=primeOrderCount p j.val (p j)+1:=
    congrArg (fun d:Digit (primeOrderPeriod p)=>d.val.2) he
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij|hji
  · have hh:=primeOrderCount_mono p (show i.val+1≤j.val by omega) (p i)
    rw [primeOrderCount_succ,ite_eq_left rfl] at hh
    rw [hP] at hh hL
    omega
  · have hh:=primeOrderCount_mono p (show j.val+1≤i.val by omega) (p j)
    rw [primeOrderCount_succ,ite_eq_left rfl] at hh
    rw [←hP] at hh hL
    omega

theorem primeOrderPool_last_mem {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) {r:ℕ} (hr:r∈primeOrderPool p i) :
    primeOrderDigit p hp i∈modulusSupport (primeOrderPeriod p) r := by
  obtain ⟨hr2,hfact,_⟩:=primeOrderPool_factorization p hp i hr
  apply (mem_modulusSupport _ _ _).mpr
  change p i^(primeOrderCount p i.val (p i)+1)∣r
  exact ((hp i).pow_dvd_iff_le_factorization (by omega)).mpr hfact.ge

theorem primeOrderPool_earlier {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) {r:ℕ} (hr:r∈primeOrderPool p i)
    (x:Digit (primeOrderPeriod p)) (hx:x∈modulusSupport (primeOrderPeriod p) r) :
    ∃ j:Fin m,j.val≤i.val∧primeOrderDigit p hp j=x := by
  obtain ⟨hr2,_,hfact⟩:=primeOrderPool_factorization p hp i hr
  have hd := (mem_modulusSupport _ _ x).mp hx
  have hlevel:=((digit_prime _ x).pow_dvd_iff_le_factorization (by omega)).mp hd
  obtain ⟨j,hj,hP,hL⟩:=primeOrderCount_occurrence p (i.val+1) (digitAlphabet _ x)
    (digitLevel _ x) i.isLt (digitLevel_pos _ x) (hlevel.trans (hfact _))
  refine ⟨j,by omega,Subtype.ext ?_⟩
  change (p j,primeOrderCount p j.val (p j)+1)=x.val
  change p j=x.val.1 at hP
  change primeOrderCount p j.val x.val.1+1=x.val.2 at hL
  rw [hP,hL]

noncomputable def primeOrderTerminalDigit {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) :
    Digit (primeOrderPeriod p) :=
  ⟨(2,primeOrderCount p m 2+1),by
    apply (mem_digitLocations _ _ _).mpr
    have hN:=primeOrderPeriod_factorization p hp 2
    rw [ite_eq_left rfl] at hN
    exact ⟨by change 2∈(primeOrderPeriod p).factorization.support
              exact Finsupp.mem_support_iff.mpr (by omega),by omega,hN.ge⟩⟩

theorem primeOrderTerminalDigit_not_aux {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (j:Fin m) : primeOrderDigit p hp j≠primeOrderTerminalDigit p hp := by
  intro h
  have hP:p j=2:=congrArg (fun x:Digit (primeOrderPeriod p)=>x.val.1) h
  have hL:primeOrderCount p j.val (p j)+1=primeOrderCount p m 2+1:=
    congrArg (fun x:Digit (primeOrderPeriod p)=>x.val.2) h
  have hh:=primeOrderCount_mono p (show j.val+1≤m from j.isLt) (p j)
  rw [primeOrderCount_succ,ite_eq_left rfl,hP] at hh
  rw [hP] at hL
  omega

theorem primeOrderDigit_complete {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (x:Digit (primeOrderPeriod p)) :
    x=primeOrderTerminalDigit p hp∨∃ j:Fin m,primeOrderDigit p hp j=x := by
  have hj:=digitLevel_pos _ x
  have hL:=digitLevel_le _ x
  rw [primeOrderPeriod_factorization p hp] at hL
  by_cases hh:digitLevel _ x≤primeOrderCount p m (digitAlphabet _ x)
  · obtain ⟨j,_,he,hF⟩:=primeOrderCount_occurrence p m (digitAlphabet _ x) (digitLevel _ x)
      le_rfl hj hh
    exact Or.inr ⟨j,Subtype.ext (by
      change (p j,primeOrderCount p j.val (p j)+1)=x.val
      change p j=x.val.1 at he
      change primeOrderCount p j.val x.val.1+1=x.val.2 at hF
      rw [he,hF])⟩
  · left
    by_cases hPrime:digitAlphabet _ x=2
    · apply Subtype.ext
      change x.val=(2,primeOrderCount p m 2+1)
      have he:x.val.1=2:=hPrime
      have hF:x.val.2=primeOrderCount p m 2+1:=by
        rw [hPrime,ite_eq_left rfl] at hL
        rw [hPrime] at hh
        change x.val.2≤_ at hL
        change ¬x.val.2≤_ at hh
        omega
      exact Prod.ext he hF
    · rw [ite_eq_right hPrime,add_zero] at hL
      exact False.elim (hh hL)

end Erdos1189
