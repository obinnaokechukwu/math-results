module
public import Erdos1189.PhysicalAuxSchedule
public import Erdos1189.PhysicalCoreDigits
public import Erdos1189.Extension
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Literal augmented integer roster. The auxiliary rows are
constructed by their actual ordered ending digits. -/
def physicalAugmentedModuli (N m:ℕ) (e:Fin m ↪ Digit N)
    (M:Fin m→Finset ℕ) (T:Finset ℕ) : Finset ℕ :=
  T∪Finset.univ.biUnion (fun j=>physicalEndingRows N (e j) (M j))

/-- Every terminal row has a genuine nonauxiliary prime. It cannot
coincide with an ending row, whose entire prime-factor roster
belongs to the auxiliary prime set. Inspection is expressed solely
as actual divisibility of terminal moduli or later multipliers. -/
def physicalAuxiliaryExtension (N m:ℕ) (S:Finset ℕ)
    (e:Fin m ↪ Digit N) (M:Fin m→Finset ℕ) (T:Finset ℕ)
    (hS:∀ j,digitAlphabet N (e j)∈S)
    (hAll:∀ i:Digit N,digitAlphabet N i∈S→∃ j,e j=i)
    (hOrder:∀ k j:Fin m,
      (digitAlphabet N (e k)<digitAlphabet N (e j) ∨
       (digitAlphabet N (e k)=digitAlphabet N (e j) ∧
        digitLevel N (e k)≤digitLevel N (e j))) → k.val≤j.val)
    (hCard:∀ j,(M j).card=digitAlphabet N (e j)-1)
    (hMult:∀ j d,d∈M j→0<d ∧ d.primeFactors⊆S ∧
       ∀ q∈d.primeFactors,q<digitAlphabet N (e j))
    (hTerm:∀ r∈T,∃ q∈r.primeFactors,q∉S)
    (hInspect:∀ j,
      (∃ r∈T,digitAlphabet N (e j)^digitLevel N (e j)∣r) ∨
      ∃ k:Fin m,j.val<k.val ∧ ∃ d∈M k,
        digitAlphabet N (e j)^digitLevel N (e j)∣d) :
    AuxiliaryExtension (digitAlphabet N) (modulusSupport N) m where
  toAuxiliarySchedule:=physicalAuxiliarySchedule N m S e M hS hAll hOrder hCard hMult
  terminal:=T
  oldSupport:=coreOnlySupport N S
  disjoint_terminal j:=by
    apply Finset.disjoint_left.mpr
    intro n hnT hn
    obtain ⟨q,hq,hqS⟩:=hTerm n hnT
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hn
    have h:=hMult j d hd
    rw [auxiliary_modulus_primeFactors
      (digitAlphabet N (e j)) (digitLevel N (e j)) d
      (digit_prime N (e j)) (digitLevel_pos N (e j)) h.1] at hq
    rcases Finset.mem_insert.mp hq with he|he
    · exact hqS (he.symm ▸ hS j)
    · exact hqS (h.2.1 he)
  old_exact r _ i:=by
    unfold coreOnlySupport
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hi,hn⟩
      exact ⟨hi,fun j he=>hn (he ▸ hS j)⟩
    · rintro ⟨hi,hn⟩
      refine ⟨hi,fun h=>?_⟩
      obtain ⟨j,hj⟩:=hAll i h
      exact hn j hj
  reaches j:=by
    rcases hInspect j with h|h
    · obtain ⟨r,hr,hd⟩:=h
      exact Or.inl ⟨r,hr,(mem_modulusSupport N _ (e j)).mpr hd⟩
    · obtain ⟨k,hk,d,hd,hdiv⟩:=h
      let r:=digitAlphabet N (e k)^digitLevel N (e k)*d
      exact Or.inr ⟨k,hk,r,Finset.mem_image.mpr ⟨d,hd,rfl⟩,
        (mem_modulusSupport N _ (e j)).mpr (dvd_mul_of_dvd_right hdiv _)⟩

/-- Actual arithmetic extension yields an irreducible set of
distinct integer moduli, with arbitrary reassignment allowed.
The terminal row support is its actual nonauxiliary prime digits. -/
theorem physical_extension_irreducible (N m:ℕ) (S:Finset ℕ)
    (e:Fin m ↪ Digit N) (M:Fin m→Finset ℕ) (T:Finset ℕ)
    (hN:0<N) (hS:∀ j,digitAlphabet N (e j)∈S)
    (hAll:∀ i:Digit N,digitAlphabet N i∈S→∃ j,e j=i)
    (hOrder:∀ k j:Fin m,
      (digitAlphabet N (e k)<digitAlphabet N (e j) ∨
       (digitAlphabet N (e k)=digitAlphabet N (e j) ∧
        digitLevel N (e k)≤digitLevel N (e j))) → k.val≤j.val)
    (hCard:∀ j,(M j).card=digitAlphabet N (e j)-1)
    (hMult:∀ j d,d∈M j→0<d ∧ d.primeFactors⊆S ∧
       ∀ q∈d.primeFactors,q<digitAlphabet N (e j))
    (hTerm:∀ r∈T,∃ q∈r.primeFactors,q∉S)
    (hInspect:∀ j,
      (∃ r∈T,digitAlphabet N (e j)^digitLevel N (e j)∣r) ∨
      ∃ k:Fin m,j.val<k.val ∧ ∃ d∈M k,
        digitAlphabet N (e j)^digitLevel N (e j)∣d)
    (hTermI:RowIrreducible (digitAlphabet N) (coreOnlySupport N S) T)
    (hTermDiv:∀ r∈T,r∣N)
    (hAuxDiv:∀ j d,d∈M j→digitAlphabet N (e j)^digitLevel N (e j)*d∣N) :
    Irreducible (physicalAugmentedModuli N m e M T) := by
  let E:=physicalAuxiliaryExtension N m S e M T hS hAll hOrder hCard hMult hTerm hInspect
  have hI:=extend_irreducible E (digitAlphabet_ge_two N) hTermI
  change RowIrreducible (digitAlphabet N) (modulusSupport N)
    (physicalAugmentedModuli N m e M T) at hI
  have hValid:ValidModuli (physicalAugmentedModuli N m e M T):=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · obtain ⟨q,hq,_⟩:=hTerm n hn
      exact (Nat.prime_of_mem_primeFactors hq).two_le.trans (Nat.le_of_mem_primeFactors hq)
    · obtain ⟨j,_,hnj⟩:=Finset.mem_biUnion.mp hn
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hnj
      have hp:=digitAlphabet_ge_two N (e j)
      have hj:=digitLevel_pos N (e j)
      have hpow:digitAlphabet N (e j)≤digitAlphabet N (e j)^digitLevel N (e j):=by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<digitAlphabet N (e j)) hj
      have hd0:1≤d:=(hMult j d hd).1
      have hm:=Nat.mul_le_mul_left (digitAlphabet N (e j)^digitLevel N (e j)) hd0
      rw [Nat.mul_one] at hm
      exact hp.trans (hpow.trans hm)
  have hDiv:∀ n∈physicalAugmentedModuli N m e M T,n∣N:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact hTermDiv n hn
    · obtain ⟨j,_,hnj⟩:=Finset.mem_biUnion.mp hn
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hnj
      exact hAuxDiv j d hd
  exact ((primeDigitEncoding _ N hValid hN hDiv).irreducible_iff hValid Finset.Subset.rfl).mpr hI

end Erdos1189
