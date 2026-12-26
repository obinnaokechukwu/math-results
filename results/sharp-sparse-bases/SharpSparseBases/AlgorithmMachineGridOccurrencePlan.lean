module
public import SharpSparseBases.AlgorithmMachineGridSupportConsistency
public import SharpSparseBases.AlgorithmMachineLocalGridPlanConstruct
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan
universe u
variable {d a:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
variable {S:GridSupports Z b}
structure OccPlan (S:GridSupports Z b) (q:Job X Y b a) (sizes:Fin d→ℕ) where
  alphabet:∀i,Z i≃Fin (sizes i)
  fixed:∀j:Occ q,Option (Z j.2)
  support:∀j,S (occurrence q j).val=rankSupport (alphabet j.2) (fixed j)

abbrev occRadix {q:Job X Y b a} (p:OccPlan S q sizes) (j:Fin (arity q*d)):ℕ:=
  let z:Occ q:=finProdFinEquiv.symm j
  rankRadix (sizes z.2) (p.fixed z)

noncomputable def occEquiv {q:Job X Y b a} (p:OccPlan S q sizes):
    (∀j,Fin (occRadix p j))≃OccAssignment S q:=by
  let f:Fin (arity q*d)≃Occ q:=finProdFinEquiv.symm
  let e: (∀j,Fin (occRadix p j))≃(∀j:Fin (arity q*d),↥(S (occurrence q (f j)).val)) :=
    Equiv.piCongrRight (fun j=>(rankSupportEquiv (p.alphabet (f j).2) (p.fixed (f j))).trans
      (Equiv.subtypeEquivRight (fun a=>by rw [p.support (f j)];rfl)))
  exact e.trans (Equiv.piCongrLeft (fun j:Occ q=>↥(S (occurrence q j).val)) f)

noncomputable def occDecode {q:Job X Y b a} (p:OccPlan S q sizes) (x:∀j,Fin (occRadix p j)) (j:Occ q):
    ↥(S (occurrence q j).val):=occEquiv p x j

theorem occEquiv_eval {q:Job X Y b a} (p:OccPlan S q sizes) (x:∀j,Fin (occRadix p j)) (j:Occ q):
    occEquiv p x j=occDecode p x j:=rfl

theorem occDecode_value {q:Job X Y b a} (p:OccPlan S q sizes) (x:∀j,Fin (occRadix p j)) (i:Fin (arity q*d)):
    (occDecode p x (finProdFinEquiv.symm i)).val=
      rankValue (p.alphabet (finProdFinEquiv.symm i).2) (p.fixed (finProdFinEquiv.symm i)) (x i):=by
  unfold occDecode occEquiv
  dsimp only
  rw [Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
  rfl

def occConstants {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m):
    Fin (constCount (arity q*d) (arity q))→ℕ:=
  Fin.addCases
    (fun j=>let z:Occ q:=finProdFinEquiv.symm j
      match p.fixed z with | none=>0 | some v=>(p.alphabet z.2 v).val)
    (fun j=>let z:Fin (arity q)×Fin 2:=finProdFinEquiv.symm j
      if z.2.val=0 then (rx (cells q z.1).1).val else (ry (cells q z.1).2.2).val)

def occSlot {q:Job X Y b a} (p:OccPlan S q sizes) (j:Occ q):
    Fin (arity q*d+constCount (arity q*d) (arity q)) :=
  if (p.fixed j).isSome then Fin.natAdd (arity q*d) (Fin.castAdd (arity q*2) (finProdFinEquiv j))
  else Fin.castAdd (constCount (arity q*d) (arity q)) (finProdFinEquiv j)

def occRefs {q:Job X Y b a} (p:OccPlan S q sizes) (j:Fin (arity q)):
    List (Fin (arity q*d+constCount (arity q*d) (arity q))) :=
  rowSource (arity q*d) (arity q) j :: (List.ofFn (fun i=>occSlot p (j,i)) ++ [lastSource (arity q*d) (arity q) j])

theorem occRefs_length {q:Job X Y b a} (p:OccPlan S q sizes) (j:Fin (arity q)):
    (occRefs p j).length=d+2:=by simp [occRefs]

def occRoute {q:Job X Y b a} (p:OccPlan S q sizes):
    Fin (arity q*(d+2))→Fin (arity q*d+constCount (arity q*d) (arity q)):=
  fun j=>let z:Fin (arity q)×Fin (d+2):=finProdFinEquiv.symm j
    (occRefs p z.1)[z.2.val]'(by rw [occRefs_length];exact z.2.isLt)

def occSourceValues {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m)
    (x:∀j,Fin (occRadix p j)):Fin (arity q*d+constCount (arity q*d) (arity q))→ℕ:=
  Fin.addCases (fun j=>(x j).val) (occConstants p rx ry)

theorem occ_row_value {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m)
    (x:∀j,Fin (occRadix p j)) (j:Fin (arity q)):
    occSourceValues p rx ry x (rowSource (arity q*d) (arity q) j)=(rx (cells q j).1).val:=by
  unfold occSourceValues rowSource
  rw [Fin.addCases_right]
  unfold occConstants
  rw [Fin.addCases_right,Equiv.symm_apply_apply]
  rfl
theorem occ_last_value {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m)
    (x:∀j,Fin (occRadix p j)) (j:Fin (arity q)):
    occSourceValues p rx ry x (lastSource (arity q*d) (arity q) j)=(ry (cells q j).2.2).val:=by
  unfold occSourceValues lastSource
  rw [Fin.addCases_right]
  unfold occConstants
  rw [Fin.addCases_right,Equiv.symm_apply_apply]
  rfl
theorem occ_slot_value {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m)
    (x:∀j,Fin (occRadix p j)) (j:Occ q):
    occSourceValues p rx ry x (occSlot p j)=(p.alphabet j.2 (occDecode p x j).val).val := by
  obtain ⟨i,rfl⟩:=finProdFinEquiv.symm.surjective j
  rw [occDecode_value,rankValue_flat]
  unfold occSlot
  rw [Equiv.apply_symm_apply]
  by_cases hf:p.fixed (finProdFinEquiv.symm i)=none
  · simp only [hf,Option.isSome_none,Bool.false_eq_true,ite_false,Option.map_none,Option.getD_none]
    unfold occSourceValues
    rw [Fin.addCases_left]
  · obtain ⟨v,hv⟩:∃ v,p.fixed (finProdFinEquiv.symm i)=some v:=by
      cases h:p.fixed (finProdFinEquiv.symm i) <;> simp_all
    simp only [hv,Option.isSome_some,ite_true,Option.map_some,Option.getD_some]
    unfold occSourceValues
    rw [Fin.addCases_right]
    unfold occConstants
    rw [Fin.addCases_left];dsimp only;rw [hv]

theorem occ_routed_refs {q:Job X Y b a} (p:OccPlan S q sizes)
    (src:Fin (arity q*d+constCount (arity q*d) (arity q))→ℕ) (j:Fin (arity q)):
    List.ofFn (LocalRoutedAtom.routed (occRoute p) src j)=(occRefs p j).map src:=by
  apply List.ext_getElem
  · simp [occRefs_length]
  · intro i hi hi'
    rw [List.getElem_ofFn,List.getElem_map]
    simp [LocalRoutedAtom.routed,occRoute,Equiv.symm_apply_apply]
theorem occ_routed_key {q:Job X Y b a} (p:OccPlan S q sizes) {n m:ℕ} (rx:X≃Fin n) (ry:Y≃Fin m)
    (x:∀j,Fin (occRadix p j)) (j:Fin (arity q)):
    List.ofFn (LocalRoutedAtom.routed (occRoute p) (occSourceValues p rx ry x) j)=
      LocalGridMembership.key rx p.alphabet ry ((cells q j).1,fun i=>(occDecode p x (j,i)).val,(cells q j).2.2):=by
  rw [occ_routed_refs]
  simp [occRefs,occ_row_value,occ_last_value,LocalGridMembership.key]
  funext i;exact occ_slot_value p rx ry x (j,i)

end SharpSparseBases.Algorithm.Binary.GridJobs
