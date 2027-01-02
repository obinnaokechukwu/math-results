module
public import Erdos1189.NamedSubsetCount
public import Erdos1189.PrimeDigitModel
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators
namespace Erdos1189

/-- The support roster determines the actual divisor of a fixed period. -/
theorem modulusSupport_factorization_le {N n m : ℕ} (hn : n≠0) (hm : m≠0)
    (hd : n∣N) (hN : N≠0) (hs : modulusSupport N n⊆modulusSupport N m) :
    n.factorization≤m.factorization := by
  intro p
  by_contra hbad
  have hlt : m.factorization p<n.factorization p := lt_of_not_ge hbad
  have hj : 0<n.factorization p := by omega
  have hNle := (Nat.factorization_le_iff_dvd hn hN).mpr hd p
  have hpN : p∈N.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  let i : Digit N := ⟨(p,n.factorization p),(mem_digitLocations N p _).mpr ⟨hpN,hj,hNle⟩⟩
  have hp := digit_prime N i
  have hni : i∈modulusSupport N n := (mem_modulusSupport N n i).mpr
    ((hp.pow_dvd_iff_le_factorization hn).mpr (by rfl))
  have hmle := (hp.pow_dvd_iff_le_factorization hm).mp ((mem_modulusSupport N m i).mp (hs hni))
  change n.factorization p≤m.factorization p at hmle
  omega

theorem modulusSupport_injective_divisors {N n m : ℕ} (hN : N≠0)
    (hn : n≠0) (hm : m≠0) (hdn : n∣N) (hdm : m∣N)
    (he : modulusSupport N n=modulusSupport N m) : n=m := by
  apply Nat.dvd_antisymm
  · exact (Nat.factorization_le_iff_dvd hn hm).mp (modulusSupport_factorization_le hn hm hdn hN (by rw [he]))
  · exact (Nat.factorization_le_iff_dvd hm hn).mp (modulusSupport_factorization_le hm hn hdm hN (by rw [he]))

def digitFiber {N : ℕ} (D : Finset (Digit N)) (p : ℕ) : Finset (Digit N) :=
  D.filter fun i=>digitAlphabet N i=p

def inspectedFiber {N : ℕ} (D : Finset (Digit N)) (p n : ℕ) : Finset (Digit N) :=
  digitFiber D p ∩ modulusSupport N n

/-- For fixed prime, the intersections of any two prefixes with a scattered
finite set of digit levels are nested. -/
theorem inspectedFiber_nested {N n m : ℕ} (hn : n≠0) (hm : m≠0)
    (D : Finset (Digit N)) (p : ℕ) (h : n.factorization p≤m.factorization p) :
    inspectedFiber D p n⊆inspectedFiber D p m := by
  intro i hi
  obtain ⟨hD,hnS⟩ := Finset.mem_inter.mp hi
  have hpi := (Finset.mem_filter.mp hD).2
  have hp := digit_prime N i
  have hpow := (hp.pow_dvd_iff_le_factorization hn).mp ((mem_modulusSupport N n i).mp hnS)
  have hle : n.factorization (digitAlphabet N i)≤m.factorization (digitAlphabet N i) := by simpa only [hpi] using h
  exact Finset.mem_inter.mpr ⟨hD,(mem_modulusSupport N m i).mpr ((hp.pow_dvd_iff_le_factorization hm).mpr (hpow.trans hle))⟩

theorem inspectedFiber_eq_of_card_eq {N n m : ℕ} (hn : n≠0) (hm : m≠0)
    (D : Finset (Digit N)) (p : ℕ) (hcard : (inspectedFiber D p n).card=(inspectedFiber D p m).card) :
    inspectedFiber D p n=inspectedFiber D p m := by
  rcases le_total (n.factorization p) (m.factorization p) with h | h
  · exact Finset.eq_of_subset_of_card_le (inspectedFiber_nested hn hm D p h) hcard.ge
  · exact (Finset.eq_of_subset_of_card_le (inspectedFiber_nested hm hn D p h) hcard.le).symm

/-- Count intersections with scattered prime-prefix digits via one genuine
prefix-length index in a finite interval for every prime. -/
theorem prefix_fiber_count (N : ℕ) (D : Finset (Digit N)) (P : Finset ℕ)
    (hP : D.image (digitAlphabet N)⊆P) (R : Finset ℕ) (hR : ∀ n∈R,n≠0)
    (hinj : ∀ n∈R,∀ m∈R,D∩modulusSupport N n=D∩modulusSupport N m→n=m) :
    R.card ≤ ∏ p∈P,((digitFiber D p).card+1) := by
  classical
  let f : R → (∀ p : P, Fin ((digitFiber D p.val).card+1)) := fun n p =>
    ⟨(inspectedFiber D p.val n.val).card,by
      have hh : (inspectedFiber D p.val n.val).card≤(digitFiber D p.val).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega⟩
  have hf : Function.Injective f := by
    intro n m hnm
    apply Subtype.ext
    apply hinj n.val n.property m.val m.property
    ext i
    by_cases hi : i∈D
    · let p : P := ⟨digitAlphabet N i,hP (Finset.mem_image_of_mem _ hi)⟩
      have hc := congrArg Fin.val (congrFun hnm p)
      have he := inspectedFiber_eq_of_card_eq (hR _ n.property) (hR _ m.property) D p.val hc
      have hfi : i∈digitFiber D p.val := Finset.mem_filter.mpr ⟨hi,rfl⟩
      have hh : i∈inspectedFiber D p.val n.val ↔ i∈inspectedFiber D p.val m.val := by rw [he]
      simpa [inspectedFiber,hfi,hi] using hh
    · simp [hi]
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_pi] at hcard
  simp only [Fintype.card_fin] at hcard
  rw [Finset.univ_eq_attach P] at hcard
  have he : (∏ p∈P.attach,((digitFiber D p.val).card+1))=∏ p∈P,((digitFiber D p).card+1) :=
    Finset.prod_attach P (fun p=>((digitFiber D p).card+1))
  exact hcard.trans_eq he

end Erdos1189
