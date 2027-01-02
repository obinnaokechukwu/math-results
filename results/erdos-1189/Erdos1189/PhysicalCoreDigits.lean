module
public import Erdos1189.ModulusIdentity
public import Erdos1189.DigitEmbeddingTransport
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Actual core-prime valuations are unchanged by disjoint auxiliary
multipliers. The original set support consists only of first digits. -/
theorem core_modulus_factorization (C P:Finset ℕ) (d q:ℕ)
    (hd:0<d) (hP:∀ p∈P,p.Prime) (hD:Disjoint d.primeFactors C)
    (hq:q.Prime) (hqC:q∈C) :
    ((∏ p∈P,p)*d).factorization q = if q∈P then 1 else 0 := by
  have hp0:0<∏ p∈P,p:=Finset.prod_pos (fun p hp=>(hP p hp).pos)
  have hn:¬q∣d:=fun he=>Finset.disjoint_left.mp hD (hq.mem_primeFactors he hd.ne') hqC
  rw [Nat.factorization_mul hp0.ne' hd.ne',add_apply,
    distinct_prime_product_factorization P hP,Nat.factorization_eq_zero_of_not_dvd hn,add_zero]

theorem core_modulus_first_digit (N:ℕ) (C P:Finset ℕ) (d:ℕ)
    (hd:0<d) (hP:∀ p∈P,p.Prime) (hD:Disjoint d.primeFactors C)
    (i:Digit N) (hiC:digitAlphabet N i∈C) :
    i∈modulusSupport N ((∏ p∈P,p)*d) ↔
      digitAlphabet N i∈P ∧ digitLevel N i=1 := by
  have hm:0<(∏ p∈P,p)*d:=Nat.mul_pos (Finset.prod_pos (fun p hp=>(hP p hp).pos)) hd
  rw [mem_modulusSupport,(digit_prime N i).pow_dvd_iff_le_factorization hm.ne',
      core_modulus_factorization C P d (digitAlphabet N i) hd hP hD (digit_prime N i) hiC]
  have hi:=digitLevel_pos N i
  by_cases h:digitAlphabet N i∈P <;> simp [h] <;> omega

/-- Every original distinct prime label gives a distinct literal
first digit of the actual ambient period. -/
def coreDigitEmbedding {ι:Type*} (N:ℕ) (p:ι→ℕ)
    (hp:Function.Injective p) (hN:∀ i,p i∈N.primeFactors) : ι↪Digit N where
  toFun i:=⟨(p i,1),(mem_digitLocations N (p i) 1).mpr
    ⟨hN i,le_rfl,by
      have h:N.factorization (p i)≠0:=Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization];exact hN i)
      omega⟩⟩
  inj' a b h:=hp (congrArg (fun i:Digit N=>i.val.1) h)

theorem coreDigitEmbedding_alphabet {ι:Type*} (N:ℕ) (p:ι→ℕ)
    (hp:Function.Injective p) (hN:∀ i,p i∈N.primeFactors) (i:ι) :
    digitAlphabet N (coreDigitEmbedding N p hp hN i)=p i := rfl

/-- Actual old core support means discard auxiliary-prime coordinates.
The exact old support is the image of the actual original labelled
prime set under the first-digit embedding. -/
def coreOnlySupport (N:ℕ) (S:Finset ℕ) (n:ℕ) : Finset (Digit N) :=
  (modulusSupport N n).filter (fun i=>digitAlphabet N i∉S)

theorem coreOnlySupport_exact {ι:Type*} [DecidableEq ι]
    (N:ℕ) (p:ι→ℕ) (hp:Function.Injective p) (hN:∀ i,p i∈N.primeFactors)
    (S C:Finset ℕ) (hSC:Disjoint S C) (hC:∀ i,p i∈C)
    (U:Finset ι) (d:ℕ) (hd:0<d) (hD:d.primeFactors⊆S)
    (n:ℕ) (hn:n=(∏ i∈U,p i)*d) :
    coreOnlySupport N S n = U.map (coreDigitEmbedding N p hp hN) := by
  classical
  let P:=U.image p
  have hP:∀ q∈P,q.Prime:=by
    intro q hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
    exact Nat.prime_of_mem_primeFactors (hN i)
  have hPC:P⊆C:=by
    intro q hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
    exact hC i
  have hdC:Disjoint d.primeFactors C:=Finset.disjoint_left.mpr
    (fun q hq hqC=>Finset.disjoint_left.mp hSC (hD hq) hqC)
  have hprod:(∏ q∈P,q)=(∏ i∈U,p i):=Finset.prod_image (fun a _ b _ he=>hp he)
  have hn':n=(∏ q∈P,q)*d:=by rw [hprod,←hn]
  have hm:0<n:=hn'.symm ▸ Nat.mul_pos (Finset.prod_pos (fun q hq=>(hP q hq).pos)) hd
  have hqOnly (i:Digit N) (hi:i∈modulusSupport N n) (hnot:digitAlphabet N i∉S):
      digitAlphabet N i∈C := by
    let q:=digitAlphabet N i
    have hqd:q∣n:=(dvd_pow_self _ (digitLevel_pos N i).ne').trans
      ((mem_modulusSupport N n i).mp hi)
    have hqm:q∈n.primeFactors:=(digit_prime N i).mem_primeFactors hqd hm.ne'
    rw [hn',Nat.primeFactors_mul (Finset.prod_ne_zero_iff.mpr (fun q hq=>(hP q hq).ne_zero)) hd.ne',
      squarefree_product_primeFactors P hP] at hqm
    exact hPC ((Finset.mem_union.mp hqm).resolve_right (fun he=>hnot (hD he)))
  ext i
  constructor
  · intro hi
    have h:=Finset.mem_filter.mp hi
    have hiC:=hqOnly i h.1 h.2
    have hfirst:digitAlphabet N i∈P ∧ digitLevel N i=1:=
      (core_modulus_first_digit N C P d hd hP hdC i hiC).mp (hn' ▸ h.1)
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hfirst.1
    refine Finset.mem_map.mpr ⟨a,ha,?_⟩
    apply Subtype.ext
    exact Prod.ext he hfirst.2.symm
  · intro hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hi
    let i:=coreDigitEmbedding N p hp hN a
    have hiC:digitAlphabet N i∈C:=hC a
    have hfirst:digitAlphabet N i∈P ∧ digitLevel N i=1:=
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩
    have hSupport:= (core_modulus_first_digit N C P d hd hP hdC i hiC).mpr hfirst
    exact Finset.mem_filter.mpr ⟨hn'.symm ▸ hSupport,
      fun h=>Finset.disjoint_left.mp hSC h hiC⟩

end Erdos1189
