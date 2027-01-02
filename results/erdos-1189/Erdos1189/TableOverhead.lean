module
public import Erdos1189.ConstructionSizeChange
public import Erdos1189.PhysicalAmbientPeriod
public import Erdos1189.PatternPrimeRosters
public import Mathlib.Data.Fintype.Option
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- At most h occupied bin positions give a genuine injection of
actual types into padded words of length h. -/
theorem constructionType_card_bound
    (hLen:∀ A:ConstructionType large u x,A.val.card≤h) :
    Fintype.card (ConstructionType large u x)≤(Fintype.card I+1)^h := by
  let f (A:ConstructionType large u x) : Fin h→Option I:=
    paddedPrimeSlots A.val h (hLen A)
  have hf:Function.Injective f:=by
    intro A B he
    apply Subtype.ext
    ext a
    rw [paddedPrimeSlots_iff A.val h (hLen A),paddedPrimeSlots_iff B.val h (hLen B)]
    change (∃ i,f A i=some a) ↔ (∃ i,f B i=some a)
    rw [he]
  have hc:=Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using hc

/-- The actual Wstar count at any switch is bounded by the total
number of pattern types times the largest copy multiplicity. -/
theorem constructionWstar_bound
    (w:ConstructionType large u x→ℕ) (H:ℕ)
    (hw:∀ A,w A≤H) (hLen:∀ A:ConstructionType large u x,A.val.card≤h)
    (j:Fin b) :
    constructionWstar w j≤(Fintype.card I+1)^h*H := by
  rw [constructionWstar_sum]
  calc
    _ ≤ ∑ _A:{A:ConstructionType large u x // constructionLast A=j},H:=
      Finset.sum_le_sum (fun A _=>hw A.val)
    _ = Fintype.card {A:ConstructionType large u x // constructionLast A=j}*H:=by simp
    _ ≤ Fintype.card (ConstructionType large u x)*H:=
      Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    _ ≤ _ :=Nat.mul_le_mul_right _ (constructionType_card_bound hLen)

omit [DecidableEq I] in
/-- Total genuine retained primes bounded by the actual prime
label cutoff: the dependent bin roster maps injectively to
positive integers through P. -/
theorem total_bin_primes_le (p:∀ a,Q a→ℕ) (P:ℕ)
    (hInjective:Function.Injective (fun j:Σ a:I,Q a=>p j.1 j.2))
    (hp:∀ a q,0<p a q ∧ p a q≤P) :
    (∑ a:I,Fintype.card (Q a))≤P := by
  let f (j:Σ a:I,Q a):Fin P:=⟨p j.1 j.2-1,by have h:=hp j.1 j.2;omega⟩
  have hf:Function.Injective f:=by
    intro a b he
    have h1:=congrArg Fin.val he
    have ha:=hp a.1 a.2
    have hb:=hp b.1 b.2
    apply hInjective
    change p a.1 a.2-1=p b.1 b.2-1 at h1
    change p a.1 a.2=p b.1 b.2
    omega
  have hc:=Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hc

/-- Exact base overhead is at most Y². For p≥2 and e≥1,
p*e≤p^e, while the actual maximal prime power divides some
integer at most Y. -/
theorem base_primePowerCost_bound (Y:ℕ) :
    primePowerCost (basePeriod Y)≤Y*Y := by
  have hpPower (p e:ℕ) (hp:2≤p) (he:0<e) : p*e≤p^e:=by
    induction e with
    | zero=>omega
    | succ e ih =>
      by_cases he0:e=0
      · subst e; simp
      · have h:=ih (Nat.pos_of_ne_zero he0)
        have hpe:p≤p^e:=by simpa using Nat.pow_le_pow_right (by omega:0<p) (Nat.pos_of_ne_zero he0)
        rw [pow_succ,Nat.mul_succ]
        have hh:=Nat.mul_le_mul_right p h
        have hh':2*p^e≤p^e*p:=by
          rw [Nat.mul_comm 2]
          exact Nat.mul_le_mul_left _ hp
        omega
  rw [primePowerCost,Nat.support_factorization]
  have hsum : (∑ p∈(basePeriod Y).primeFactors,(basePeriod Y).factorization p*(p-1))≤
      ∑ _p∈(basePeriod Y).primeFactors,Y:=by
    apply Finset.sum_le_sum
    intro p hp
    have hh:=(basePeriod_primeFactor_iff Y p).mp hp
    have he:0<(basePeriod Y).factorization p:=Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    calc
      _ ≤ (basePeriod Y).factorization p*p:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p*(basePeriod Y).factorization p:=Nat.mul_comm _ _
      _ ≤ p^(basePeriod Y).factorization p:=hpPower p _ hh.1.two_le he
      _ ≤ Y:=basePeriod_max_power_le hh.1 hh.2
  have hcard:(basePeriod Y).primeFactors.card≤Y:=by
    have hsub:(basePeriod Y).primeFactors⊆Finset.Icc 1 Y:=fun p hp=>
      let hh:=(basePeriod_primeFactor_iff Y p).mp hp
      Finset.mem_Icc.mpr ⟨hh.1.one_lt.le,hh.2⟩
    simpa using Finset.card_le_card hsub
  exact hsum.trans (by simp only [Finset.sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ hcard)

/-- Total count of the actual five original control blocks.
Code-prime rows are charged once per actual bin prime, not h
times per prime. Switch-prime rows are charged at most D per
actual large bin prime in each switch. -/
theorem constructionControl_card_bound
    (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
    (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ)
    (Smax Tmax Pmax:ℕ)
    (hS:∀ a v,s a v≤Smax) (hT:∀ i,t i≤Tmax)
    (hC:∀ a q,(∑ v:Fin h,c a q v)≤Pmax)
    (hN:(∑ a:I,Fintype.card (Q a))≤Pmax) :
    Fintype.card (ConstructionControl large root s t l D c W)≤
      root+Fintype.card I*h*Smax+b*Tmax+Pmax*Pmax+b*D*Pmax := by
  classical
  have hcode:(∑ a:I,∑ v:Fin h,(s a v-l a))≤Fintype.card I*h*Smax:=by
    calc
      _ ≤ ∑ _a:I,∑ _v:Fin h,Smax:=Finset.sum_le_sum (fun a _=>
        Finset.sum_le_sum (fun v _=>(Nat.sub_le _ _).trans (hS a v)))
      _ = _:=by simp [←Nat.mul_assoc]
  have hswitch:(∑ i:Fin b,(t i-1))≤b*Tmax:=by
    calc
      _ ≤ ∑ _i:Fin b,Tmax:=Finset.sum_le_sum (fun i _=>(Nat.sub_le _ _).trans (hT i))
      _ = _:=by simp
  have hc:(∑ a:I,∑ q:Q a,∑ v:Fin h,c a q v)≤Pmax*Pmax:=by
    calc
      _ ≤ ∑ a:I,∑ _q:Q a,Pmax:=Finset.sum_le_sum (fun a _=>
        Finset.sum_le_sum (fun q _=>hC a q))
      _ = (∑ a:I,Fintype.card (Q a))*Pmax:=by
        simp [Finset.sum_mul]
      _ ≤ _:=Nat.mul_le_mul_right _ hN
  have hpartial (i:Fin b) : (∑ j:{j:Fin b // j≤i},Fintype.card (Q (large j.val)))≤Pmax:=by
    let f (j:{j:Fin b // j≤i}):I:=large j.val
    have hf:Function.Injective f:=fun a b he=>Subtype.ext (large.injective he)
    let U:Finset I:=(Finset.univ:Finset {j:Fin b // j≤i}).image f
    calc
      _ = ∑ a∈U,Fintype.card (Q a):=by
        unfold U
        rw [Finset.sum_image hf.injOn]
      _ ≤ ∑ a:I,Fintype.card (Q a):=Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _:=hN
  have hSP:switchPrimeCount large Q D W≤b*D*Pmax:=by
    unfold switchPrimeCount
    calc
      _ ≤ ∑ i:Fin b,∑ j:{j:Fin b // j≤i},Fintype.card (Q (large j.val))*D:=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.sub_le _ _))))
      _ ≤ ∑ _i:Fin b,Pmax*D:=Finset.sum_le_sum (fun i _=>by
        rw [←Finset.sum_mul]
        exact Nat.mul_le_mul_right D (hpartial i))
      _ = _:=by simp [Nat.mul_left_comm,Nat.mul_comm]
  unfold ConstructionControl
  simp only [Fintype.card_sum]
  rw [switchPrime_card]
  simp only [Fintype.card_sigma,Fintype.card_fin]
  omega

end Erdos1189
