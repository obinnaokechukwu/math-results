module
public import SharpSparseBases.AlgorithmGreedy
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Executable explicit finite dependent product orders.
No Classical choice or Finset.toList is used. The product order
comes from the supplied axis lists and is complete without duplicates
when the individual lists are. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def enumeratePi : (n : ℕ)→(A : Fin n→Type)→(∀ i,List (A i))→List (∀ i,A i)
  | 0,_,_=>[fun i=>Fin.elim0 i]
  | n+1,A,xs=>
    (xs 0).flatMap fun a=>(enumeratePi n (fun i=>A i.succ) (fun i=>xs i.succ)).map
      (fun f=>Fin.cons a f)

theorem enumeratePi_mem {n : ℕ} {A : Fin n→Type} (xs : ∀ i,List (A i))
    (f : ∀ i,A i) : f∈enumeratePi n A xs ↔ ∀ i,f i∈xs i := by
  induction n with
  | zero=>
    have he : f=(fun i=>Fin.elim0 i) := funext fun i=>Fin.elim0 i
    subst f
    simp [enumeratePi]
  | succ n ih=>
    rw [enumeratePi,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hm⟩
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
      have hh:∀ i,g i∈xs i.succ := (ih _ _).mp hg
      exact Fin.cases ha hh
    · intro h
      refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i=>f i.succ,(ih _ _).mpr (fun i=>h i.succ),?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> rfl

theorem enumeratePi_length {n : ℕ} {A : Fin n→Type} (xs : ∀ i,List (A i)) :
    (enumeratePi n A xs).length=∏ i,(xs i).length := by
  induction n with
  | zero=>simp [enumeratePi]
  | succ n ih=>
    simp [enumeratePi,List.length_flatMap,List.sum_replicate,Fin.prod_univ_succ,ih]

theorem enumeratePi_nodup {n : ℕ} {A : Fin n→Type} (xs : ∀ i,List (A i))
    (h : ∀ i,(xs i).Nodup) : (enumeratePi n A xs).Nodup := by
  induction n with
  | zero=>simp [enumeratePi]
  | succ n ih=>
    unfold enumeratePi
    rw [List.nodup_flatMap]
    refine ⟨fun a _=>(ih _ (fun i=>h i.succ)).map ?_,?_⟩
    · intro f g he
      funext i
      exact congrFun he i.succ
    · apply (h 0).imp
      intro a c hne z hz₁ hz₂
      obtain ⟨f,_,hf⟩ := List.mem_map.mp hz₁
      obtain ⟨g,_,hg⟩ := List.mem_map.mp hz₂
      exact hne (congrFun (hf.trans hg.symm) 0)

def enumIndex {d : ℕ} (b : Fin d→ℕ) : List (∀ i,Fin (b i)) :=
  enumeratePi d (fun i=>Fin (b i)) (fun _i=>List.ofFn id)

theorem enumIndex_complete {d : ℕ} (b : Fin d→ℕ) (p : ∀ i,Fin (b i)) : p∈enumIndex b := by
  rw [enumIndex,enumeratePi_mem]
  intro i
  exact List.mem_ofFn.mpr ⟨p i,rfl⟩

theorem enumIndex_nodup {d : ℕ} (b : Fin d→ℕ) : (enumIndex b).Nodup := by
  unfold enumIndex
  apply enumeratePi_nodup
  intro i
  exact List.nodup_ofFn.mpr Function.injective_id

end SharpSparseBases.Algorithm
