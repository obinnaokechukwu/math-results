module
public import Erdos1189.SwitchPrimeAlphabet
public import Erdos1189.PatternPrimeRosters
public import Erdos1189.ControlExclusionMembership

@[expose] public section
namespace Erdos1189
open scoped BigOperators

private theorem switchExcluded_empty_physical {R:Type*} [DecidableEq R] {S T:ℕ}
    (A:Finset R) (a:R → Fin S) (b:R → Fin T) (z:Fin S) :
    switchExcluded A ∅ a b z=∅ := by
  simp [switchExcluded,switchApplicable]

open scoped Classical

section Active
variable {I:Type*} [DecidableEq I] {Q:I → Type*}
variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
local notation "Row" => ConstructionRow w root s t l D c W
local notation "Coord" => ConstructionCoordinate I Q h b
local notation "Prime" => ConstructionPrime I Q
local notation "Block" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

/-- Actual incident switch-prime rows, using literal original support
membership and the physical union over every prime of the test. -/
noncomputable def switchRowsAtPrime (i:Fin b) (q:Prime) : Finset Row :=
  (allSwitchPrimeRows i).filter (fun r=>(.prime q.1 q.2:Coord)∈constructionRowSupport r)

theorem switchRowsAtPrime_exact (i:Fin b) (j:{j:Fin b // j≤i}) (q:Q (large j.val)) :
    switchRowsAtPrime (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
      i ⟨large j.val,q⟩=Block i j q := by
  ext r
  constructor
  · intro hr
    obtain ⟨hT,hs⟩:=Finset.mem_filter.mp hr
    obtain ⟨j',_,hj'⟩:=Finset.mem_biUnion.mp hT
    obtain ⟨q',_,hq'⟩:=Finset.mem_biUnion.mp hj'
    rw [switchPrimeBlock_support i j' q' r hq'] at hs
    rcases Finset.mem_insert.mp hs with he|he
    · cases he
    · have he':(.prime (large j.val) q:Coord)=.prime (large j'.val) q':=
        Finset.mem_singleton.mp he
      have hj:j.val=j'.val := large.injective (by injection he')
      have hjj:j=j':=Subtype.ext hj
      subst j'
      have hqq:q=q':=by injection he'
      subst q'
      exact hq'
  · intro hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hr⟩⟩,by rw [switchPrimeBlock_support i j q r hr];simp⟩

theorem switchRowsAtPrime_untested (i:Fin b) (q:Prime)
    (hq:∀ j:{j:Fin b // j≤i},large j.val≠q.1) :
    switchRowsAtPrime (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i q=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hT,hs⟩:=Finset.mem_filter.mp hr
  obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hT
  obtain ⟨q',_,hq'⟩:=Finset.mem_biUnion.mp hj
  rw [switchPrimeBlock_support i j q' r hq'] at hs
  rcases Finset.mem_insert.mp hs with he|he
  · cases he
  · have he':(.prime q.1 q.2:Coord)=.prime (large j.val) q':=Finset.mem_singleton.mp he
    exact hq j (by injection he';symm;assumption)

/-- Actual available prime alphabet after the active switch's chosen
symbol. The definition examines the exact relevant retained physical
row block; no other switch or code symbol is assumed fixed. -/
noncomputable def availableAfterActive (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i)) (q:Prime) :
    Finset (Fin (p q.1 q.2)) :=
  actualCodeSurvivors p R a q.1 q.2 (code q.1)\
    switchExcluded R (switchRowsAtPrime i q) (fun r=>a r (.switch i))
      (fun r=>a r (.prime q.1 q.2)) y

theorem availableAfterActive_tested (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i))
    (j:{j:Fin b // j≤i}) (q:Q (large j.val)) :
    availableAfterActive p R a code i y ⟨large j.val,q⟩=
      activePrimeAlphabet p R a i j q (code (large j.val)) y := by
  unfold availableAfterActive activePrimeAlphabet
  rw [switchRowsAtPrime_exact]

theorem availableAfterActive_untested (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i))
    (q:Prime) (hq:∀ j:{j:Fin b // j≤i},large j.val≠q.1) :
    availableAfterActive p R a code i y q=
      actualCodeSurvivors p R a q.1 q.2 (code q.1) := by
  unfold availableAfterActive
  rw [switchRowsAtPrime_untested i q hq]
  let X:Finset (Fin (p q.1 q.2)):=
    switchExcluded R ∅ (fun r=>a r (.switch i)) (fun r=>a r (.prime q.1 q.2)) y
  have hX:X=∅:=switchExcluded_empty_physical R (fun r=>a r (.switch i)) (fun r=>a r (.prime q.1 q.2)) y
  change actualCodeSurvivors p R a q.1 q.2 (code q.1)\X=_
  rw [hX,Finset.sdiff_empty]

/-- Membership of the actual available alphabet excludes each
applicable physical active switch-prime row. -/
theorem availableAfterActive_avoids (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i))
    (q:Prime) (v:Fin (p q.1 q.2)) (hv:v∈availableAfterActive p R a code i y q)
    (r:Row) (hr:r∈R∩switchRowsAtPrime i q) :
    y≠a r (.switch i) ∨ v≠a r (.prime q.1 q.2) := by
  by_cases hy:y=a r (.switch i)
  · right
    intro he
    unfold availableAfterActive at hv
    exact (Finset.mem_sdiff.mp hv).2 (switchExcluded_mem_of_matches R (switchRowsAtPrime i q)
      (fun r=>a r (.switch i)) (fun r=>a r (.prime q.1 q.2)) y v r hr hy.symm he.symm)
  · exact Or.inl hy

end Active
end Erdos1189
