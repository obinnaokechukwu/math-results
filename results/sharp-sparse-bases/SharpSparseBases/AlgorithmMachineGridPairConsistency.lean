module
public import SharpSparseBases.AlgorithmMachineGridConsistency
public import SharpSparseBases.AlgorithmMachineGridPairLoop
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan
universe u
variable {d a:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [∀i,DecidableEq (Z i)]

abbrev Occ (q:Job X Y b a):=Fin (arity q)×Fin d
abbrev OccPair (q:Job X Y b a):={p : Fin (arity q)×Fin (arity q)×Fin d // p.1≠p.2.1}
def occPair (q:Job X Y b a) (p:OccPair q):GridPairLoop.Pair (arity q*d):=
  ⟨(finProdFinEquiv (p.val.1,p.val.2.2),finProdFinEquiv (p.val.2.1,p.val.2.2)),by
    intro h
    exact p.property (congrArg Prod.fst (finProdFinEquiv.injective h))⟩
noncomputable def pairs (q:Job X Y b a):
    Fin (Fintype.card (OccPair q))→GridPairLoop.Pair (arity q*d):=
  fun i=>occPair q ((Fintype.equivFin (OccPair q)).symm i)

def slots (q:Job X Y b a) (j:Fin (arity q*d)):ℕ:=
  let p:Occ q:=finProdFinEquiv.symm j
  ((cells q p.1).2.1 p.2).val

def values {S:GridSupports Z b} (q:Job X Y b a) (rz:∀i,Z i≃Fin (sizes i)) (v:OccAssignment S q)
    (j:Fin (arity q*d)):ℕ:=
  let p:Occ q:=finProdFinEquiv.symm j
  (rz p.2 (v p).val).val

omit [∀i,DecidableEq (Z i)] in
theorem consistent_same_axis {S:GridSupports Z b} (q:Job X Y b a)
    (rz:∀i,Z i≃Fin (sizes i)) (v:OccAssignment S q):
    Consistent (occurrence q) (fun p=>↥(S p.val)) v ↔
      ∀ (j k:Fin (arity q)) (i:Fin d),((cells q j).2.1 i).val=((cells q k).2.1 i).val →
        (rz i (v (j,i)).val).val=(rz i (v (k,i)).val).val := by
  constructor
  · intro h j k i he
    have hh:occurrence q (j,i)=occurrence q (k,i):=by
      apply Subtype.ext
      exact Sigma.ext rfl (heq_of_eq (Fin.ext he))
    have hv:=h (j,i) (k,i) hh
    let f:(Σp:↥(touched q),↥(S p.val))→ℕ:=fun p=>(rz p.1.val.1 p.2.val).val
    exact congrArg f hv
  · intro h p p' he
    have hax:p.2=p'.2:=congrArg (fun t:↥(touched q)=>t.val.1) he
    rcases p with ⟨j,i⟩
    rcases p' with ⟨k,i'⟩
    dsimp only at hax
    subst i'
    have slotEq:((cells q j).2.1 i).val=((cells q k).2.1 i).val:=by
      have hh:=congrArg Subtype.val he
      exact congrArg (fun s:GridSlot b=>s.2.val) hh
    have valueEq:(v (j,i)).val=(v (k,i)).val:=(rz i).injective (Fin.ext (h j k i slotEq))
    apply Sigma.ext he
    -- Same source support slot and same underlying labelled value.
    have aux {s t:↥(touched q)} (h:s=t) (x:↥(S s.val)) (y:↥(S t.val))
        (hy:HEq x.val y.val):HEq x y:=by
      subst t
      exact heq_of_eq (Subtype.ext (eq_of_heq hy))
    exact aux he _ _ (heq_of_eq valueEq)

omit [∀i,DecidableEq (Z i)] in
theorem pairLoop_consistent {S:GridSupports Z b} (q:Job X Y b a)
    (rz:∀i,Z i≃Fin (sizes i)) (v:OccAssignment S q):
    GridPairLoop.all (pairs q) (slots q) (values q rz v)=true ↔
      Consistent (occurrence q) (fun p=>↥(S p.val)) v := by
  rw [GridPairLoop.all_true,consistent_same_axis q rz v]
  constructor
  · intro h j k i he
    by_cases hj:j=k
    · subst k;rfl
    · let p:OccPair q:=⟨(j,k,i),hj⟩
      have hh:=h (Fintype.equivFin (OccPair q) p)
      unfold pairs at hh
      rw [Equiv.symm_apply_apply] at hh
      unfold occPair slots values at hh
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
      exact hh he
  · intro h n
    let p:OccPair q:=(Fintype.equivFin (OccPair q)).symm n
    change slots q (occPair q p).val.1=slots q (occPair q p).val.2 → values q rz v (occPair q p).val.1=values q rz v (occPair q p).val.2
    unfold occPair slots values
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h p.val.1 p.val.2.1 p.val.2.2

omit [∀i,DecidableEq (Z i)] in
theorem pair_card (q:Job X Y b a):
    Fintype.card (OccPair q)≤(arity q)^2*d:=by
  calc
    _ ≤ Fintype.card (Fin (arity q)×Fin (arity q)×Fin d):=Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ :=by simp [Fintype.card_prod,pow_two,mul_assoc]

omit [∀i,DecidableEq (Z i)] in
theorem encoded_consistency {S:GridSupports Z b} (q:Job X Y b a)
    (rz:∀i,Z i≃Fin (sizes i)) (v:OccAssignment S q) (U:ℕ) (hU:∀i,b i≤U) (hsize:∀i,sizes i≤U) (reg:GridPairLoop.Reg):
    ∃ t≤(arity q)^2*d*(8*U+12)+1,
      ConditionalTM2.Ticks (Turing.TM2.step (GridPairLoop.machine (pairs q))) t
        (GridPairLoop.cfg (some (GridPairLoop.start true)) reg (slots q) (values q rz v))
        (GridPairLoop.cfg none
          (some (GridPairLoop.all (pairs q) (slots q) (values q rz v))) (slots q) (values q rz v)) ∧
      (GridPairLoop.all (pairs q) (slots q) (values q rz v)=true ↔ Consistent (occurrence q) (fun p=>↥(S p.val)) v) :=by
  have hs (j:Fin (arity q*d)):slots q j≤U:=by
    unfold slots
    exact (Fin.isLt _).le.trans (hU _)
  have hx (j:Fin (arity q*d)):values q rz v j≤U:=by
    unfold values
    exact (Fin.isLt _).le.trans (hsize _)
  obtain ⟨t,ht,h⟩:=GridPairLoop.encoded (pairs q) (slots q) (values q rz v) U hs hx reg
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (pair_card q)) _),h,pairLoop_consistent q rz v⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
