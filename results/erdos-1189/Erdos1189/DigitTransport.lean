module
public import Erdos1189.DigitModel

@[expose] public section
namespace Erdos1189

universe u
variable {ι:Type u} {p:ι→ℕ}

/-- A faithful finite digit encoding of a fixed ambient family of
moduli. Surjectivity means that every full word is realized by an
actual integer; congruence is tested exactly on each modulus's support.
The concrete CRT construction below supplies this structure. -/
structure DigitEncoding (S:Finset ℕ) (p:ι→ℕ) (support:ℕ→Finset ι) where
  word:ℤ→Word p
  onto:Function.Surjective word
  hit_iff:∀ n∈S,∀ z a:ℤ, (n:ℤ)∣z-a↔∀ i∈support n,word z i=word a i

theorem DigitEncoding.covers_encode {S T:Finset ℕ} {support:ℕ→Finset ι}
    (E:DigitEncoding S p support) (hT:T⊆S) (a:ℕ→ℤ) (ha:Covers T a) :
    RowCovers support T (fun n=>E.word (a n)) := by
  intro w
  obtain ⟨z,hz⟩:=E.onto w
  obtain ⟨n,hn,hHit⟩:=ha z
  refine ⟨n,hn,?_⟩
  rw [←hz]
  exact (E.hit_iff n (hT hn) z (a n)).mp hHit

theorem DigitEncoding.covers_decode {S T:Finset ℕ} {support:ℕ→Finset ι}
    (E:DigitEncoding S p support) (hT:T⊆S)
    (a:ℕ→Word p) (ha:RowCovers support T a) :
    ∃ b:ℕ→ℤ,Covers T b := by
  classical
  let b:ℕ→ℤ:=fun n=>Classical.choose (E.onto (a n))
  have hb (n:ℕ):E.word (b n)=a n:=Classical.choose_spec (E.onto (a n))
  refine ⟨b,?_⟩
  intro z
  obtain ⟨n,hn,hHit⟩:=ha (E.word z)
  refine ⟨n,hn,(E.hit_iff n (hT hn) z (b n)).mpr ?_⟩
  intro i hi
  exact (hHit i hi).trans (congrFun (hb n).symm i)

/-- Every retained subfamily uses the same ambient word model,
including subfamilies with arbitrary newly prescribed row symbols. -/
theorem DigitEncoding.coverable_iff {S T:Finset ℕ} {support:ℕ→Finset ι}
    (E:DigitEncoding S p support) (hS:ValidModuli S) (hT:T⊆S) :
    Coverable T ↔ RowCoverable p support T := by
  constructor
  · rintro ⟨_,a,ha⟩
    exact ⟨fun n=>E.word (a n),E.covers_encode hT a ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨validModuli_subset hT hS,E.covers_decode hT a ha⟩

/-- Faithful integer/digit irreducibility equivalence. The reverse
direction transports every possible reassignment after deletion,
rather than merely the original residue witness. -/
theorem DigitEncoding.irreducible_iff {S T:Finset ℕ} {support:ℕ→Finset ι}
    (E:DigitEncoding S p support) (hS:ValidModuli S) (hT:T⊆S) :
    Irreducible T ↔ RowIrreducible p support T := by
  constructor
  · intro h
    refine ⟨(E.coverable_iff hS hT).mp h.1,?_⟩
    intro U hU hc
    have hs:U⊆S:=(Finset.ssubset_iff_subset_ne.mp hU).1.trans hT
    exact h.2 U hU ((E.coverable_iff hS hs).mpr hc)
  · intro h
    refine ⟨(E.coverable_iff hS hT).mpr h.1,?_⟩
    intro U hU hc
    have hs:U⊆S:=(Finset.ssubset_iff_subset_ne.mp hU).1.trans hT
    exact h.2 U hU ((E.coverable_iff hS hs).mp hc)

end Erdos1189
