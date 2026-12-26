module
public import SharpSparseBases.AlgorithmMachineGridPairConsistency
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}

def ordinalValues {S:GridSupports Z b} (q:Job X Y b a)
    (rank:∀s:GridSlot b,↥(S s)≃Fin (S s).card) (v:OccAssignment S q)
    (j:Fin (arity q*d)):ℕ:=
  let p:Occ q:=finProdFinEquiv.symm j
  (rank (occurrence q p).val (v p)).val

theorem consistent_ord {S:GridSupports Z b} (q:Job X Y b a)
    (rank:∀s:GridSlot b,↥(S s)≃Fin (S s).card) (v:OccAssignment S q):
    Consistent (occurrence q) (fun p=>↥(S p.val)) v ↔
      ∀j k:Occ q,occurrence q j=occurrence q k →
        (rank (occurrence q j).val (v j)).val=(rank (occurrence q k).val (v k)).val := by
  constructor
  · intro h i j hij
    let f:(Σp:↥(touched q),↥(S p.val))→ℕ:=fun p=>(rank p.1.val p.2).val
    exact congrArg f (h i j hij)
  · intro h i j hij
    apply Sigma.ext hij
    have aux {s t:↥(touched q)} (he:s=t) (u:↥(S s.val)) (w:↥(S t.val))
        (hv:(rank s.val u).val=(rank t.val w).val):HEq u w:=by
      subst t
      exact heq_of_eq ((rank s.val).injective (Fin.ext hv))
    exact aux hij _ _ (h i j hij)

theorem ord_pair_consistent {S:GridSupports Z b} (q:Job X Y b a)
    (rank:∀s:GridSlot b,↥(S s)≃Fin (S s).card) (v:OccAssignment S q):
    GridPairLoop.all (pairs q) (slots q) (ordinalValues q rank v)=true ↔
      Consistent (occurrence q) (fun p=>↥(S p.val)) v :=by
  rw [GridPairLoop.all_true,consistent_ord q rank v]
  constructor
  · intro h i j hij
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,k'⟩
    have hk:k=k':=congrArg (fun p:↥(touched q)=>p.val.1) hij
    subst k'
    by_cases he:i=j
    · subst j;rfl
    · let p:OccPair q:=⟨(i,j,k),he⟩
      have hh:=h (Fintype.equivFin (OccPair q) p)
      unfold pairs at hh
      rw [Equiv.symm_apply_apply] at hh
      unfold occPair slots ordinalValues at hh
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
      exact hh (congrArg (fun s:↥(touched q)=>s.val.2.val) hij)
  · intro h n
    let p:OccPair q:=(Fintype.equivFin (OccPair q)).symm n
    change slots q (occPair q p).val.1=slots q (occPair q p).val.2 →
      ordinalValues q rank v (occPair q p).val.1=ordinalValues q rank v (occPair q p).val.2
    unfold occPair slots ordinalValues
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    intro he
    apply h
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (Fin.ext he))

end SharpSparseBases.Algorithm.Binary.GridJobs
