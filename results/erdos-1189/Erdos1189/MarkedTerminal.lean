module
public import Erdos1189.MarkedContraction
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

private theorem binaryPure_terminal (p : ℕ) (hp : 2≤p) (a : ℕ) :
    RowIrreducible (binaryPrimeAlphabet p) (markedSupport false a)
      (markedRows (Finset.Icc 1 a) ∅) := by
  classical
  induction a with
  | zero =>
    have hR : markedRows (Finset.Icc 1 0) ∅ = {none} := by decide
    rw [hR]
    have hp' : ∀ i,2≤binaryPrimeAlphabet p i := by intro i; cases i <;> simp [binaryPrimeAlphabet,hp]
    constructor
    · refine ⟨fun _=>zeroWord _ hp',fun w=>⟨none,by simp,?_⟩⟩
      simp [RowHits,markedSupport,binaryPrimeSupport,binaryPrefix]
    · intro S hs hcover
      obtain ⟨r,hr⟩ := rowCoverable_nonempty hp' hcover
      have hsub := (Finset.ssubset_iff_subset_ne.mp hs).1
      have he : S={none} := by
        apply Finset.Subset.antisymm hsub
        have hr' : r=none := Finset.mem_singleton.mp (hsub hr)
        simpa [hr'] using hr
      exact (Finset.ssubset_iff_subset_ne.mp hs).2 he
  | succ a ih =>
    let A := markedSupport false (a+1)
    let R := markedRows (Finset.Icc 1 (a+1)) ∅
    let N := incidentRows A R {some a}
    have hN : N = ({none,some (false,a+1)}:Finset MarkedRow) := by
      ext r
      simp only [N,mem_incidentRows,Finset.disjoint_singleton_right,not_not]
      cases r with
      | none => simp [A, R, markedSupport]
      | some r =>
        rcases r with ⟨b,j⟩
        cases b <;> simp [R,A,markedSupport]; omega
    have hm : (none : MarkedRow)∈N := by rw [hN]; simp
    have hc : N.card = binaryPrimeAlphabet p (some a) := by rw [hN]; simp [binaryPrimeAlphabet]
    have hRows : contractRows R N none = markedRows (Finset.Icc 1 a) ∅ := by
      ext r
      rw [contractRows,hN]
      cases r with
      | none => simp
      | some r =>
        rcases r with ⟨b,j⟩
        cases b <;> simp [R]; omega
    have hUnion : N.biUnion A = binaryPrimeSupport false (a+1) := by
      rw [hN]
      simp [A,markedSupport]
    have h := contract_irreducible_iff (binaryPrimeAlphabet p) A R (some a) none hm hc
    rw [hRows] at h
    apply h.mpr
    apply (rowIrreducible_support_congr _ _ _ _ ?_).mpr ih
    intro r hr
    cases r with
    | none =>
      change (N.biUnion A).erase (some a)=binaryPrimeSupport false a
      rw [hUnion,binaryPrimeSupport_erase_top]
    | some r => simp [contractSupport,A,markedSupport]

/-- Once exactly p mixed rows remain and all a pure heights remain, the
prime digit and then all binary digits contract to one unrestricted row. -/
theorem marked_terminal (p a : ℕ) (hp : 2≤p) (B : Finset ℕ)
    (hB : ∀ j∈B,j≤a) (hc : B.card=p-1) :
    RowIrreducible (binaryPrimeAlphabet p) (markedSupport true a)
      (markedRows (Finset.Icc 1 a) B) := by
  classical
  let A := markedSupport true a
  let R := markedRows (Finset.Icc 1 a) B
  let N := incidentRows A R {none}
  have hN : N=markedRows ∅ B := primeIncidentRows a _ B
  have hm : (none : MarkedRow)∈N := by rw [hN]; simp
  have hcard : N.card=binaryPrimeAlphabet p none := by
    rw [hN,markedRows_card,Finset.card_empty,hc]
    change 1+0+(p-1)=p
    omega
  have hRows : contractRows R N none = markedRows (Finset.Icc 1 a) ∅ := by
    ext r
    rw [contractRows,hN]
    cases r with
    | none => simp
    | some r =>
      rcases r with ⟨b,j⟩
      cases b <;> simp [R]
  have hUnion : N.biUnion A = binaryPrimeSupport true a := by
    ext i
    constructor
    · intro hi
      obtain ⟨r,hr,hir⟩:=Finset.mem_biUnion.mp hi
      have hR : r∈R := (Finset.mem_filter.mp hr).1
      exact markedSupport_subset a (Finset.Icc 1 a) B (fun j hj=>(Finset.mem_Icc.mp hj).2) hB hR hir
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨none,hm,hi⟩
  have h := contract_irreducible_iff (binaryPrimeAlphabet p) A R none none hm hcard
  rw [hRows] at h
  apply h.mpr
  apply (rowIrreducible_support_congr _ _ _ _ ?_).mpr (binaryPure_terminal p hp a)
  intro r hr
  cases r with
  | none =>
    change (N.biUnion A).erase none = binaryPrimeSupport false a
    rw [hUnion]
    simp [binaryPrimeSupport,none_notMem_binaryPrefix]
  | some r => simp [contractSupport,A,markedSupport]

end Erdos1189
