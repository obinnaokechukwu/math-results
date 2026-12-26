module
public import SharpSparseBases.AlgorithmMachineGridScoreSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
open GridLocalPlan
universe u v
section Generic
variable {I J:Type u} (f:I→J) (A:J→Type v)
def Consistent (v:∀i,A (f i)):Prop :=
  ∀i j, f i=f j → (⟨f i,v i⟩:Σj,A j)=⟨f j,v j⟩

theorem cast_apply {j k:J} (h:j=k) (g:∀j,A j):cast (congrArg A h) (g j)=g k:=by
  subst k;rfl

theorem sigma_cast {j k:J} (h:j=k) (v:A j):
    (⟨k,cast (congrArg A h) v⟩:Σj,A j)=⟨j,v⟩:=by
  subst k;rfl

noncomputable def consistentEquiv (hf:Function.Surjective f):
    (∀j,A j) ≃ {v : ∀i,A (f i) // Consistent f A v} where
  toFun g:=⟨fun i=>g (f i),by intro i j h;exact congrArg (fun k=> (⟨k,g k⟩:Σj,A j)) h⟩
  invFun v j:=cast (congrArg A (Classical.choose_spec (hf j))) (v.val (Classical.choose (hf j)))
  left_inv g:=by
    funext j
    exact cast_apply A (Classical.choose_spec (hf j)) g
  right_inv v:=by
    apply Subtype.ext
    funext i
    have h:=v.property (Classical.choose (hf (f i))) i (Classical.choose_spec (hf (f i)))
    have hh:= (sigma_cast A (Classical.choose_spec (hf (f i))) (v.val (Classical.choose (hf (f i))))).trans h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2

end Generic
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

def occurrence (q:Job X Y b a) (p:Fin (arity q)×Fin d):↥(touched q) :=
  ⟨⟨p.2,(cells q p.1).2.1 p.2⟩,cells_mem q p.1 p.2⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem occurrence_surj (q:Job X Y b a):Function.Surjective (occurrence q):=by
  intro s
  rcases s with ⟨s,hs⟩
  cases q with
  | inl q=>
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hs
    refine ⟨(0,i),Subtype.ext ?_⟩
    exact hi
  | inr q=>
    cases q with
    | inl q=>
      rcases Finset.mem_union.mp hs with h|h
      · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        refine ⟨(0,i),Subtype.ext ?_⟩
        simpa [occurrence,cells,withinCells] using hi
      · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        refine ⟨(1,i),Subtype.ext ?_⟩
        simpa [occurrence,cells,withinCells] using hi
    | inr q=>
      obtain ⟨t,_,h⟩:=Finset.mem_biUnion.mp hs
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        refine ⟨(finProdFinEquiv (t,0),i),Subtype.ext ?_⟩
        simpa [occurrence,cells,crossCells] using hi
      · obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        refine ⟨(finProdFinEquiv (t,1),i),Subtype.ext ?_⟩
        simpa [occurrence,cells,crossCells] using hi

abbrev OccAssignment (S:GridSupports Z b) (q:Job X Y b a):=
  ∀p:Fin (arity q)×Fin d, ↥(S (occurrence q p).val)

abbrev ConsistentAssignment (S:GridSupports Z b) (q:Job X Y b a):=
  {v:OccAssignment S q // Consistent (occurrence q) (fun p=>↥(S p.val)) v}

noncomputable def occurrenceEquiv (S:GridSupports Z b) (q:Job X Y b a):
    LocalAssignment S (touched q) ≃ ConsistentAssignment S q :=
  consistentEquiv (occurrence q) (fun p=>↥(S p.val)) (occurrence_surj q)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem occurrenceEquiv_eval (S:GridSupports Z b) (q:Job X Y b a) (g:LocalAssignment S (touched q))
    (p:Fin (arity q)×Fin d):
    (occurrenceEquiv S q g).val p=g (occurrence q p):=rfl

noncomputable def consistentCount (S:GridSupports Z b) (q:Job X Y b a):ℕ:=
  by classical exact (Finset.univ.filter (Consistent (occurrence q) (fun p=>↥(S p.val)))).card

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem consistentCount_eq (S:GridSupports Z b) (q:Job X Y b a):
    consistentCount S q=den S q := by
  classical
  unfold consistentCount den
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (occurrenceEquiv S q)).symm

def occGood (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (q:Job X Y b a)
    (v:OccAssignment S q):Prop :=
  geometry q=true ∧ ∀ j,((cells q j).1,(fun i=>(v (j,i)).val),(cells q j).2.2)∈F

noncomputable def goodConsistentCount (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (q:Job X Y b a):ℕ:=
  by classical exact (Finset.univ.filter fun v:OccAssignment S q=>Consistent (occurrence q) (fun p=>↥(S p.val)) v ∧ occGood F S q v).card

omit [DecidableEq X] [∀i,DecidableEq (Z i)] [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem occGood_equiv (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (q:Job X Y b a) (g:LocalAssignment S (touched q)):
    occGood F S q (occurrenceEquiv S q g).val ↔
      geometry q=true ∧ ∀j,((cells q j).1,gridValue (supportGrid (localExtend S (touched q) base g))
        (cells q j).2.1,(cells q j).2.2)∈F :=by
  have h (j:Fin (arity q)): (fun i=>((occurrenceEquiv S q g).val (j,i)).val)=
      gridValue (supportGrid (localExtend S (touched q) base g)) (cells q j).2.1:=by
    funext i
    simp [occurrenceEquiv_eval,occurrence,gridValue,supportGrid,localExtend,cells_mem]
  simp only [occGood,h]; rfl

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem goodConsistentCount_eq (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (q:Job X Y b a):goodConsistentCount F S q=num F S base q:=by
  classical
  unfold goodConsistentCount num
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  apply Fintype.card_congr
  let e:=occurrenceEquiv S q
  exact {
    toFun:=fun v=>⟨e.symm ⟨v.val,v.property.1⟩,by
      apply (occGood_equiv F S base q _).mp
      rw [e.apply_symm_apply]
      exact v.property.2⟩
    invFun:=fun g=>⟨(e g.val).val,(e g.val).property,(occGood_equiv F S base q _).mpr g.property⟩
    left_inv:=by intro v;apply Subtype.ext;change (e (e.symm ⟨v.val,v.property.1⟩)).val=v.val;rw [e.apply_symm_apply]
    right_inv:=by intro g;apply Subtype.ext;change e.symm (e g.val)=g.val;exact e.symm_apply_apply _ }

end SharpSparseBases.Algorithm.Binary.GridJobs
