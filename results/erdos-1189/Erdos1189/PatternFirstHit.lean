module
public import Erdos1189.PatternPrescription
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The manuscript first nonzero label argument, literally on actual
prime selections and actual pattern row identities. It applies to
every test i, without assuming anything about unselected digits. -/
theorem construction_pattern_first_hit {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (p:ConstructionCoordinate I Q h b → ℕ) (hp:∀ c,0<p c)
    (hlabel:∀ j q,constructionWstar w j<p (.prime (large j) q))
    (selected:∀ a,Q a) (test:Fin b) (word:Word p)
    (hsmall:∀ a,(∀ j:Fin b,large j≠a) →
      (word (.prime a (selected a))).val=0)
    (hlarge:∀ j≤test,(word (.prime (large j) (selected (large j)))).val≤constructionWstar w j)
    (htest:0<(word (.prime (large test) (selected (large test)))).val) :
    ∃ r:ConstructionPattern Q w,RowHits (constructionPatternSupport (h:=h))
      (constructionPatternPrescription p hp hlabel) r word := by
  classical
  let Pos:Finset (Fin b):=Finset.univ.filter fun j=>
    j≤test ∧ 0<(word (.prime (large j) (selected (large j)))).val
  have hpTest:test∈Pos:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,htest⟩
  let j:=Pos.min' ⟨test,hpTest⟩
  have hj : j∈Pos:=Finset.min'_mem _ _
  have hj1:= (Finset.mem_filter.mp hj).2
  have hjpos:0<(word (.prime (large j) (selected (large j)))).val:=hj1.2
  have hjle:(word (.prime (large j) (selected (large j)))).val≤constructionWstar w j:=
    hlarge j hj1.1
  let label:Fin (constructionWstar w j):=
    ⟨(word (.prime (large j) (selected (large j)))).val-1,by omega⟩
  let z:= (constructionLabelIndex w j).symm label
  let A:=z.1.val
  have hA:constructionLast A=j:=z.1.property
  let r:ConstructionPattern Q w:=⟨A,(fun a=>selected a.val),z.2⟩
  have hlabelVal : constructionLabelValue r=
      (word (.prime (large j) (selected (large j)))).val := by
    rw [constructionLabelValue_of_label j z (fun a=>selected a.val)]
    have hz := (constructionLabelIndex w j).apply_symm_apply label
    change (constructionLabelIndex w j z).val+1=_
    rw [hz]
    change (word (.prime (large j) (selected (large j)))).val-1+1=_
    omega
  have hlast:constructionLastCoordinate (h:=h) r=.prime (large j) (selected (large j)) := by
    change ConstructionCoordinate.prime (large (constructionLast A))
      (selected (large (constructionLast A)))=_
    rw [hA]
  refine ⟨r,?_⟩
  intro c hc
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hc
  subst c
  change word (.prime a.val (selected a.val))=
    constructionPatternPrescription p hp hlabel r (.prime a.val (selected a.val))
  apply Fin.ext
  rw [constructionPatternPrescription_val,hlast,hlabelVal]
  by_cases he:.prime a.val (selected a.val)=
      (.prime (large j) (selected (large j)):ConstructionCoordinate I Q h b)
  · rw [ite_eq_left he,he]
  · rw [ite_eq_right he]
    by_cases hh:∃ k:Fin b,large k=a.val
    · obtain ⟨k,hk⟩:=hh
      have hkA:large k∈A.val:=hk ▸ a.property
      have hkj:=constructionLast_ge A k hkA
      rw [hA] at hkj
      have hne:k≠j:=by
        intro e
        subst k
        apply he
        rw [hk]
      have hlt:k<j:=lt_of_le_of_ne hkj hne
      have hzero:(word (.prime (large k) (selected (large k)))).val=0:=by
        by_contra h
        have hkPos:k∈Pos:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hkj.trans hj1.1,Nat.pos_of_ne_zero h⟩
        exact (not_le_of_gt hlt) (Finset.min'_le _ _ hkPos)
      exact (congrArg (fun a:I=>(word (.prime a (selected a))).val) hk.symm).trans hzero
    · exact hsmall a.val (fun k hk=>hh ⟨k,hk⟩)

end Erdos1189
