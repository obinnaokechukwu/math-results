module
public import Erdos1189.MarkedBinaryModel
public import Erdos1189.Contraction
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem rowIrreducible_support_congr {ι ρ : Type*} [DecidableEq ρ]
    (p : ι → ℕ) (A B : ρ → Finset ι) (R : Finset ρ)
    (h : ∀ r∈R, A r = B r) :
    RowIrreducible p A R ↔ RowIrreducible p B R := by
  have hc (S : Finset ρ) (hs : S ⊆ R) : RowCoverable p A S ↔ RowCoverable p B S := by
    constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,fun w => ?_⟩ <;>
      obtain ⟨r,hr,hh⟩ := ha w
    · exact ⟨r,hr,by simpa only [RowHits, h r (hs hr)] using hh⟩
    · exact ⟨r,hr,by simpa only [RowHits, ← h r (hs hr)] using hh⟩
  constructor
  · intro hA
    exact ⟨(hc R Finset.Subset.rfl).mp hA.1,fun S hs hB =>
      hA.2 S hs ((hc S (Finset.ssubset_iff_subset_ne.mp hs).1).mpr hB)⟩
  · intro hB
    exact ⟨(hc R Finset.Subset.rfl).mpr hB.1,fun S hs hA =>
      hB.2 S hs ((hc S (Finset.ssubset_iff_subset_ne.mp hs).1).mp hA)⟩

theorem binaryPrimeSupport_erase_top (b : Bool) (a : ℕ) :
    (binaryPrimeSupport b (a+1)).erase (some a) = binaryPrimeSupport b a := by
  ext i
  cases i with
  | none => simp
  | some i =>
    simp only [Finset.mem_erase, some_mem_binaryPrimeSupport]
    constructor
    · rintro ⟨hne,hlt⟩
      have hia : i≠a := fun he=>hne (congrArg some he)
      omega
    · intro hlt
      exact ⟨fun he=>by have hia := Option.some.inj he; omega,by omega⟩

theorem markedTopContract (p a : ℕ) (P B : Finset ℕ)
    (hP : ∀ h∈P,h≤a+1) (hB : ∀ h∈B,h≤a+1)
    (hcard : (incidentRows (markedSupport true (a+1)) (markedRows P B)
      {some a}).card=2) :
    RowIrreducible (binaryPrimeAlphabet p) (markedSupport true (a+1)) (markedRows P B) ↔
      RowIrreducible (binaryPrimeAlphabet p) (markedSupport true a)
        (markedRows (P.erase (a+1)) (B.erase (a+1))) := by
  classical
  let A := markedSupport true (a+1)
  let R := markedRows P B
  let N := incidentRows A R {some a}
  have hN : N=markedRows (P.filter fun h=>a<h) (B.filter fun h=>a<h) :=
    binaryIncidentRows (a+1) a (by omega) P B
  have hm : (none : MarkedRow)∈N := by rw [hN]; simp
  have hRows : contractRows R N none = markedRows (P.erase (a+1)) (B.erase (a+1)) := by
    ext r
    rw [contractRows,hN]
    cases r with
    | none => simp
    | some r =>
      rcases r with ⟨b,j⟩
      cases b with
      | false =>
        simp only [R,Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_sdiff,
          pure_mem_markedRows,Finset.mem_filter,Finset.mem_erase]
        constructor
        · rintro ⟨hj,hnot⟩
          exact ⟨fun he=>hnot ⟨hj,by omega⟩,hj⟩
        · rintro ⟨hne,hj⟩
          exact ⟨hj,fun h=>hne (by have := hP j hj; omega)⟩
      | true =>
        simp only [R,Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_sdiff,
          mixed_mem_markedRows,Finset.mem_filter,Finset.mem_erase]
        constructor
        · rintro ⟨hj,hnot⟩
          exact ⟨fun he=>hnot ⟨hj,by omega⟩,hj⟩
        · rintro ⟨hne,hj⟩
          exact ⟨hj,fun h=>hne (by have := hB j hj; omega)⟩
  have hUnion : N.biUnion A = binaryPrimeSupport true (a+1) := by
    ext i
    constructor
    · intro hi
      obtain ⟨r,hr,hir⟩:=Finset.mem_biUnion.mp hi
      have hR : r∈R := (Finset.mem_filter.mp hr).1
      exact markedSupport_subset (a+1) P B hP hB hR hir
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨none,hm,hi⟩
  have hc := contract_irreducible_iff (binaryPrimeAlphabet p) A R (some a) none hm hcard
  rw [hRows] at hc
  refine hc.trans (rowIrreducible_support_congr _ _ _ _ ?_)
  intro r hr
  cases r with
  | none =>
    change (N.biUnion A).erase (some a) = binaryPrimeSupport true a
    rw [hUnion,binaryPrimeSupport_erase_top]
  | some r =>
    simp [contractSupport,A,markedSupport]
end Erdos1189
