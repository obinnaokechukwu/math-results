module

public import DoubleCritical.ProductGraph
public import DoubleCritical.Relabel
import Lean.Elab.Tactic.Omega

/-! Section 7: in the join of R copies of a vertex-critical graph, only
within-copy edges can save a single color. The decomposition is literal
even for a singleton index set (the residual join may be empty).
This supplies the target list reduction, not an existence assumption. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

abbrev OtherCopies {I : Type*} (i : I) := {j : I // j ≠ i}

def splitCopyEquiv {I V : Type*} [DecidableEq I] (i : I) :
    I × V ≃ V ⊕ (OtherCopies i × V) where
  toFun z := if h : z.1 = i then Sum.inl z.2 else Sum.inr (⟨z.1,h⟩,z.2)
  invFun z := match z with
    | Sum.inl x => (i,x)
    | Sum.inr (j,x) => (j.val,x)
  left_inv := by
    rintro ⟨j,x⟩
    by_cases h : j=i
    · subst j
      simp
    · simp [h]
  right_inv := by
    rintro (x | ⟨j,x⟩)
    · simp
    · simp [j.property]

def splitCopyIso {I V : Type*} [DecidableEq I] (F : SimpleGraph V) (i : I) :
    copyJoin (I:=I) F ≃g join F (copyJoin (I:=OtherCopies i) F) where
  toEquiv := splitCopyEquiv i
  map_rel_iff' := by
    rintro ⟨j,x⟩ ⟨k,y⟩
    by_cases hj : j=i <;> by_cases hk : k=i
    · subst j
      subst k
      simp [splitCopyEquiv,join,copyJoin]
    · subst j
      simp [splitCopyEquiv,join,copyJoin,hk,Ne.symm hk]
    · subst k
      simp [splitCopyEquiv,join,copyJoin,hj]
    · simp [splitCopyEquiv,join,copyJoin,hj,hk,Subtype.ext_iff]

theorem splitCopyIso_left {I V : Type*} [DecidableEq I] (F : SimpleGraph V)
    (i : I) (x : V) :
    splitCopyIso F i (i,x) = Sum.inl x := by
  simp [splitCopyIso,splitCopyEquiv]

theorem splitCopyIso_right {I V : Type*} [DecidableEq I] (F : SimpleGraph V)
    (i j : I) (x : V) (h : j ≠ i) :
    splitCopyIso F i (j,x) = Sum.inr (⟨j,h⟩,x) := by
  simp [splitCopyIso,splitCopyEquiv,h]

theorem copyJoin_delete_singleton {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (z : I×V) :
    chi (deleteVertices (copyJoin F) {z}) + 1 = chi (copyJoin (I:=I) F) := by
  classical
  rcases z with ⟨i,x⟩
  let e := splitCopyIso F i
  have he := chi_congr (deleteIso e ({(i,x)} : Set (I×V)))
  have hs : e '' ({(i,x)} : Set (I×V)) = {Sum.inl x} := by
    rw [Set.image_singleton]
    congr 1
    exact splitCopyIso_left F i x
  rw [hs,chi_delete_join_singleton_left] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  have hc := hF.2 x
  omega

theorem vertexCritical_copyJoin {I V : Type*} [Fintype I] [Fintype V]
    [Nonempty I] (F : SimpleGraph V) (hF : VertexCritical F) :
    VertexCritical (copyJoin (I:=I) F) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨v⟩ := hF.1
  exact ⟨⟨(i,v)⟩,copyJoin_delete_singleton F hF⟩

theorem copyJoin_loss_same_copy {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (i : I) (x y : V) :
    loss (copyJoin F) {(i,x),(i,y)} = loss F {x,y} := by
  classical
  let e := splitCopyIso F i
  have he := chi_delete_pair_congr e (i,x) (i,y)
  rw [show e (i,x)=Sum.inl x from splitCopyIso_left F i x,
    show e (i,y)=Sum.inl y from splitCopyIso_left F i y,
    chi_delete_join_pair_left] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  unfold loss
  omega

theorem copyJoin_loss_cross_copy {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (i j : I) (x y : V) (h : j ≠ i) :
    loss (copyJoin F) {(i,x),(j,y)} = 2 := by
  classical
  let e := splitCopyIso F i
  have he := chi_delete_pair_congr e (i,x) (j,y)
  rw [show e (i,x)=Sum.inl x from splitCopyIso_left F i x,
    show e (j,y)=Sum.inr (⟨j,h⟩,y) from splitCopyIso_right F i j y h,
    chi_delete_join_pair_cross] at he
  have ht := chi_congr e
  rw [chi_join] at ht
  have hc := hF.2 x
  have hr := copyJoin_delete_singleton F hF ((⟨j,h⟩ : OtherCopies i),y)
  unfold loss
  omega

theorem copyJoin_loss_one_targets {I V : Type*} [Fintype I] [Fintype V]
    (F : SimpleGraph V) (hF : VertexCritical F) (u v : I×V)
    (hadj : (copyJoin F).Adj u v) (hl : loss (copyJoin F) {u,v}=1) :
    ∃ i x y, u=(i,x) ∧ v=(i,y) ∧ F.Adj x y ∧ loss F {x,y}=1 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  by_cases h : j=i
  · subst j
    refine ⟨i,x,y,rfl,rfl,?_,?_⟩
    · rcases hadj with h|h
      · exact False.elim (h rfl)
      · exact h
    · rw [← copyJoin_loss_same_copy F i x y]
      exact hl
  · have hc := copyJoin_loss_cross_copy F hF i j x y h
    omega

end DoubleCritical.ProductIsolation
