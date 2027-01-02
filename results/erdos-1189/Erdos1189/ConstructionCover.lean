module
public import Erdos1189.ControlEscapeReadback
public import Erdos1189.PatternFirstHit

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The actual pattern rows and control table cover by the original
first-nonzero-label assignment. This establishes the coverable half
of the manuscript's control proposition for every allowed w. -/
theorem construction_rows_coverable {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (w:ConstructionType large u x → ℕ)
    {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ) (d:I → ℕ) (hQ:∀ a,Fintype.card (Q a)=(l a)^h)
    (hc:∀ a q,∑ v,c a q v=p a q-d a)
    (hp:∀ z,0<constructionAlphabet root s t p z)
    (hb:b≤root) (hs:∀ a v,l a≤s a v) (ht:∀ i,0<t i)
    (hd:∀ a q,d a≤p a q) (hD:∀ j q,D≤p (large j) q)
    (hW:∀ j,constructionWstar w j+1<D)
    (hsmall:∀ a,(∀ j:Fin b,large j≠a) → d a=1)
    (hlarge:∀ j,d (large j)=D) :
    RowCoverable (constructionAlphabet root s t p) constructionRowSupport
      (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))) := by
  let W:=constructionWstar w
  let A:ConstructionCoordinate I Q h b → ℕ:=constructionAlphabet root s t p
  have hlabel:∀ j q,W j<A (.prime (large j) q) :=
    fun j q=>lt_of_lt_of_le (Nat.lt_of_succ_lt (hW j)) (hD j q)
  let a:ConstructionRow w root s t l D c W → Word A :=
    fun r=>match r with
      | .inl r=>constructionPatternPrescription A hp hlabel r
      | .inr r=>controlPrescription p d hQ hc hp r
  refine ⟨a,?_⟩
  intro word
  by_cases he:∃ r:ConstructionControl large root s t l D c W,
      RowHits constructionControlSupport (controlPrescription p d hQ hc hp) r word
  · obtain ⟨r,hr⟩:=he
    refine ⟨.inr r,Finset.mem_univ _,?_⟩
    exact hr
  · have ha:∀ r:ConstructionControl large root s t l D c W,
      ¬RowHits constructionControlSupport (controlPrescription p d hQ hc hp) r word :=
      fun r hr=>he ⟨r,hr⟩
    obtain ⟨selected,i,hsmall',hlarge',hi⟩:=
      control_escape_readback p d hQ hc hp hb hs ht hd hD hW hsmall hlarge word ha
    obtain ⟨r,hr⟩:=construction_pattern_first_hit A hp hlabel selected i word hsmall' hlarge' hi
    exact ⟨.inl r,Finset.mem_univ _,hr⟩

end Erdos1189
