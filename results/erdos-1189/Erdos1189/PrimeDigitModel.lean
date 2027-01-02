module
public import Erdos1189.DigitTransport
public import Erdos1189.PrimeDigitsArithmetic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ChineseRemainder
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- The literal finite roster of all prime-power digits of N:
coordinate (p,j) uses the j-th base-p digit, starting at j=1. -/
def digitLocations (N:ℕ) : Finset (ℕ×ℕ) :=
  N.primeFactors.biUnion (fun p=>(Finset.Icc 1 (N.factorization p)).image (fun j=>(p,j)))

theorem mem_digitLocations (N p j:ℕ) :
    (p,j)∈digitLocations N ↔ p∈N.primeFactors ∧ 1≤j ∧ j≤N.factorization p := by
  unfold digitLocations
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q,hq,hh⟩
    obtain ⟨k,hk,he⟩:=Finset.mem_image.mp hh
    have hp:q=p:=congrArg Prod.fst he
    have hj:k=j:=congrArg Prod.snd he
    subst q
    subst k
    exact ⟨hq,Finset.mem_Icc.mp hk⟩
  · rintro ⟨hp,hj,hk⟩
    exact ⟨p,hp,Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hk⟩,rfl⟩⟩

abbrev Digit (N:ℕ) := {q:ℕ×ℕ // q∈digitLocations N}

def digitAlphabet (N:ℕ) (i:Digit N) : ℕ := i.val.1

def digitLevel (N:ℕ) (i:Digit N) : ℕ := i.val.2

theorem digit_prime (N:ℕ) (i:Digit N) : Nat.Prime (digitAlphabet N i) :=
  Nat.prime_of_mem_primeFactors ((mem_digitLocations N i.val.1 i.val.2).mp i.property).1

theorem digitAlphabet_ge_two (N:ℕ) (i:Digit N) : 2≤digitAlphabet N i :=
  (digit_prime N i).two_le

theorem digitLevel_pos (N:ℕ) (i:Digit N) : 0<digitLevel N i :=
  ((mem_digitLocations N i.val.1 i.val.2).mp i.property).2.1

theorem digitLevel_le (N:ℕ) (i:Digit N) : digitLevel N i≤N.factorization (digitAlphabet N i) :=
  ((mem_digitLocations N i.val.1 i.val.2).mp i.property).2.2

/-- Congruence modulo n specifies exactly those actual prime-power
coordinates dividing n, with no extra digits. -/
def modulusSupport (N n:ℕ) : Finset (Digit N) :=
  Finset.univ.filter (fun i=>digitAlphabet N i^digitLevel N i∣n)

theorem mem_modulusSupport (N n:ℕ) (i:Digit N) :
    i∈modulusSupport N n↔digitAlphabet N i^digitLevel N i∣n := by
  simp [modulusSupport]

def digitWordNat (N x:ℕ) : Word (digitAlphabet N) :=
  fun i=>⟨natDigit (digitAlphabet N i) (digitLevel N i-1) x,
    natDigit_lt (digit_prime N i).pos _ _⟩

/-- The representative of an arbitrary integer in the actual complete
residue interval, followed by its genuine finite digit word. -/
def residueNat (N:ℕ) (z:ℤ) : ℕ := (z%(N:ℤ)).toNat

def digitWord (N:ℕ) (z:ℤ) : Word (digitAlphabet N) :=
  digitWordNat N (residueNat N z)

theorem residueNat_cast {N:ℕ} (hN:0<N) (z:ℤ) :
    (residueNat N z:ℤ)=z%(N:ℤ) := by
  unfold residueNat
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (Int.natCast_pos.mpr hN)))

theorem residueNat_modEq {N n:ℕ} (hN:0<N) (hn:n∣N) (z:ℤ) :
    Int.ModEq (n:ℤ) (residueNat N z:ℤ) z := by
  rw [residueNat_cast hN]
  exact (Int.mod_modEq z (N:ℤ)).of_dvd (Int.natCast_dvd_natCast.mpr hn)

theorem residueNat_hit_iff {N n:ℕ} (hN:0<N) (hn:n∣N) (z a:ℤ) :
    (n:ℤ)∣z-a↔Nat.ModEq n (residueNat N z) (residueNat N a) := by
  have hz:=residueNat_modEq hN hn z
  have ha:=residueNat_modEq hN hn a
  constructor
  · intro h
    have hza:Int.ModEq (n:ℤ) a z:=Int.modEq_iff_dvd.mpr h
    exact Int.natCast_modEq_iff.mp (hz.trans (hza.symm.trans ha.symm))
  · intro h
    have hza:Int.ModEq (n:ℤ) z a:=hz.symm.trans ((Int.natCast_modEq_iff.mpr h).trans ha)
    exact Int.modEq_iff_dvd.mp hza.symm

/-- The actual finite support tests exactly congruence of natural
representatives modulo a positive divisor of the ambient period. -/
theorem nat_modEq_iff_modulusSupport {N n:ℕ} (hN:N≠0) (hn:n≠0) (hd:n∣N) (x y:ℕ) :
    Nat.ModEq n x y↔∀ i∈modulusSupport N n,digitWordNat N x i=digitWordNat N y i := by
  constructor
  · intro h i hi
    have hsmall:=h.of_dvd ((mem_modulusSupport N n i).mp hi)
    apply Fin.ext
    exact nat_modEq_pow_digit hsmall (by have hp:=digitLevel_pos N i;omega)
  · intro h
    apply (nat_modEq_primeFactors n x y hn).mpr
    intro p hp
    apply (nat_modEq_pow_iff_digits p (n.factorization p) x y).mpr
    intro j hj
    have hle: n.factorization p≤N.factorization p :=
      (Nat.factorization_le_iff_dvd hn hN).mpr hd p
    have hpN:p∈N.primeFactors:=by
      rw [←Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    have hmem:(p,j+1)∈digitLocations N:=
      (mem_digitLocations N p (j+1)).mpr ⟨hpN,by omega,by omega⟩
    let i:Digit N:=⟨(p,j+1),hmem⟩
    have hi:i∈modulusSupport N n:=by
      apply (mem_modulusSupport N n i).mpr
      change p^(j+1)∣n
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr (Nat.succ_le_of_lt hj)
    have he:=congrArg (fun z:Fin (digitAlphabet N i)=>z.val) (h i hi)
    change natDigit p (j+1-1) x=natDigit p (j+1-1) y at he
    simpa only [Nat.add_sub_cancel] using he

theorem digitWord_hit_iff {N n:ℕ} (hN:0<N) (hn:n≠0) (hd:n∣N) (z a:ℤ) :
    (n:ℤ)∣z-a↔∀ i∈modulusSupport N n,digitWord N z i=digitWord N a i :=
  (residueNat_hit_iff hN hd z a).trans
    (nat_modEq_iff_modulusSupport (ne_of_gt hN) hn hd _ _)

/-- Every literal word of all prime-power digits is realized by an
actual integer. First realize each prime's prefix, then apply stock
finite Chinese remainder to the distinct prime powers. -/
theorem digitWord_surjective {N:ℕ} (hN:0<N) : Function.Surjective (digitWord N) := by
  classical
  intro w
  let f (q j:ℕ):ℕ:=if h:(q,j+1)∈digitLocations N then (w ⟨(q,j+1),h⟩).val else 0
  have hEach (q:ℕ) (hq:q∈N.primeFactors) :
      ∃ a:ℕ,a<q^N.factorization q ∧ ∀ j<N.factorization q,natDigit q j a=f q j := by
    apply natDigits_realize q (Nat.prime_of_mem_primeFactors hq).pos
    intro j hj
    have hmem:(q,j+1)∈digitLocations N:=(mem_digitLocations N q (j+1)).mpr ⟨hq,by omega,by omega⟩
    unfold f
    rw [dite_eq_left hmem]
    exact (w ⟨(q,j+1),hmem⟩).isLt
  let a (q:ℕ):ℕ:=if h:q∈N.primeFactors then Classical.choose (hEach q h) else 0
  have ha (q:ℕ) (hq:q∈N.primeFactors) (j:ℕ) (hj:j<N.factorization q) :
      natDigit q j (a q)=f q j := by
    unfold a
    rw [dite_eq_left hq]
    exact (Classical.choose_spec (hEach q hq)).2 j hj
  let s (q:ℕ):ℕ:=q^N.factorization q
  have hs:∀ q∈N.primeFactors,s q≠0:=fun q hq=>pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hpp:Set.Pairwise (↑N.primeFactors:Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro q hq r hr hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne)
  let c:=Nat.chineseRemainderOfFinset a s N.primeFactors hs hpp
  have hc:c.val<N:=by
    calc
      c.val < ∏ q∈N.primeFactors, s q :=
        Nat.chineseRemainderOfFinset_lt_prod a s hs hpp
      _ = N := (Nat.prod_primeFactors_pow_factorization (ne_of_gt hN)).symm
  refine ⟨(c.val:ℤ),?_⟩
  have hres:residueNat N (c.val:ℤ)=c.val:=by
    unfold residueNat
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hc)]
    simp
  funext i
  apply Fin.ext
  change natDigit (digitAlphabet N i) (digitLevel N i-1) (residueNat N (c.val:ℤ))=(w i).val
  rw [hres]
  have hloc: i.val.1∈N.primeFactors ∧ 1≤i.val.2 ∧ i.val.2≤N.factorization i.val.1:=
    (mem_digitLocations N i.val.1 i.val.2).mp i.property
  have hmod:Nat.ModEq (i.val.1^N.factorization i.val.1) c.val (a i.val.1):=c.property _ hloc.1
  have hj:i.val.2-1<N.factorization i.val.1:=by omega
  change natDigit i.val.1 (i.val.2-1) c.val=(w i).val
  rw [nat_modEq_pow_digit hmod hj,ha _ hloc.1 _ hj]
  rcases i with ⟨⟨q,j⟩,hi⟩
  cases j with
  | zero =>
    have hh := ((mem_digitLocations N q 0).mp hi).2.1
    omega
  | succ j =>
    change f q j = (w ⟨(q,j+1),hi⟩).val
    exact dite_eq_left hi

/-- Concrete faithful CRT realization of every valid ambient moduli
family dividing the specified positive common period. -/
noncomputable def primeDigitEncoding (S:Finset ℕ) (N:ℕ) (hS:ValidModuli S) (hN:0<N)
    (hd:∀ n∈S,n∣N) : DigitEncoding S (digitAlphabet N) (modulusSupport N) where
  word:=digitWord N
  onto:=digitWord_surjective hN
  hit_iff n hn z a:=digitWord_hit_iff hN (by have h:=hS n hn;omega) (hd n hn) z a

theorem irreducible_iff_primeDigit (S:Finset ℕ) (hS:ValidModuli S) :
    Irreducible S↔RowIrreducible (digitAlphabet (commonPeriod S)) (modulusSupport (commonPeriod S)) S :=
  (primeDigitEncoding S (commonPeriod S) hS (period_pos hS) (fun _ hn=>modulus_dvd_period hn)).irreducible_iff hS Finset.Subset.rfl

end Erdos1189
