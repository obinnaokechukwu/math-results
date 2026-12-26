module
public import SharpSparseBases.AlgorithmMachineLocalGridSourceAtoms
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
open GridLocalPlan
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

abbrev RawIndex (X Y:Type u) (b:Fin d→ℕ):=X×(GridIndex b×Y)
abbrev WithinIndex (X Y:Type u) (b:Fin d→ℕ):=X×((GridIndex b×Y)×(GridIndex b×Y))
abbrev CrossJobIndex (X Y:Type u) (b:Fin d→ℕ) (a:ℕ):=X×X×Fin d×(Fin a→CrossIndex b Y)
abbrev Job (X Y:Type u) (b:Fin d→ℕ) (a:ℕ):=RawIndex X Y b ⊕ (WithinIndex X Y b ⊕ CrossJobIndex X Y b a)

def touched : Job X Y b a→Finset (GridSlot b)
  | .inl q=>tupleSlots q.2.1
  | .inr (.inl q)=>tupleSlots q.2.1.1∪tupleSlots q.2.2.1
  | .inr (.inr q)=>crossSlots q.2.2.2

abbrev arity : Job X Y b a→ℕ
  | .inl _=>1
  | .inr (.inl _)=>2
  | .inr (.inr _)=>a*2

def cells (q:Job X Y b a):Fin (arity q)→CellIndices X Y b :=
  match q with
  | .inl p=>rawCells p.1 p.2.1 p.2.2
  | .inr (.inl p)=>withinCells p.1 p.2.1 p.2.2
  | .inr (.inr p)=>crossCells p.1 p.2.1 p.2.2.2

def geometry (q:Job X Y b a):Bool :=
  match q with
  | .inl _=>true
  | .inr (.inl p)=>decide (p.2.1.2=p.2.2.2 ∧ p.2.1.1≠p.2.2.1)
  | .inr (.inr p)=>distinctAxis p.2.2.1 p.2.2.2

def coefficient (B RT:ℚ):Job X Y b a→ℚ
  | .inl _=>1
  | .inr (.inl _)=>-1
  | .inr (.inr p)=>if p.1=p.2.1 then 0 else -(RT/B)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem cells_mem (q:Job X Y b a) (j:Fin (arity q)) (i:Fin d):
    (⟨i,(cells q j).2.1 i⟩:GridSlot b)∈touched q := by
  cases q with
  | inl p=>exact rawCells_mem p.1 p.2.1 p.2.2 j i
  | inr p=>
    cases p with
    | inl q=>exact withinCells_mem q.1 q.2.1 q.2.2 j i
    | inr q=>exact crossCells_mem q.1 q.2.1 q.2.2.2 j i

def mean (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S) (q:Job X Y b a):ℚ :=
  localFiniteMean S (touched q) base (atomPredicate F (cells q) (geometry q))

def den (S:GridSupports Z b) (q:Job X Y b a):ℕ :=
  Fintype.card (LocalAssignment S (touched q))

def num (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S) (q:Job X Y b a):ℕ :=
  (Finset.univ.filter fun l:LocalAssignment S (touched q)=>
    geometry q=true ∧ ∀j,((cells q j).1,gridValue (supportGrid (localExtend S (touched q) base l))
      (cells q j).2.1,(cells q j).2.2)∈F).card

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem mean_fraction (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S) (q:Job X Y b a):
    mean F S base q=(num F S base q:ℚ)/den S q := by
  unfold mean den num localFiniteMean atomPredicate
  rw [Finset.card_filter]
  push_cast
  congr 1

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem den_pos (S:GridSupports Z b) (base:SupportAssignment S) (q:Job X Y b a):0<den S q := by
  let _ : Nonempty (LocalAssignment S (touched q)):=⟨fun i=>base i.val⟩
  exact Fintype.card_pos

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem gridEvaluate_jobs (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (a:ℕ) (B RT:ℚ):
    gridEvaluate F S base a B RT=∑ q:Job X Y b a,coefficient B RT q*mean F S base q := by
  unfold gridEvaluate
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [coefficient,mean,touched,cells,geometry,one_mul,neg_one_mul,Finset.sum_neg_distrib]
  simp_rw [rawMean_eq,withinMean_eq,crossMean_eq,Fintype.sum_prod_type]
  unfold rawEval withinEval crossEval
  simp_rw [Fintype.sum_prod_type]
  have hc (x y:X) (i:Fin d):
      (∑ p:Fin a→CrossIndex b Y,(if x=y then 0 else -(RT/B))*
        localFiniteMean S (crossSlots p) base (fun g=>if distinctAxis i p=true ∧ ∀t,
          (x,gridValue (supportGrid g) (p t).1,(p t).2.2)∈F ∧
          (y,gridValue (supportGrid g) (p t).2.1,(p t).2.2)∈F then 1 else 0))=
      -(RT*(if x≠y then (∑ p:Fin a→CrossIndex b Y,
        localFiniteMean S (crossSlots p) base (fun g=>if distinctAxis i p=true ∧ ∀t,
          (x,gridValue (supportGrid g) (p t).1,(p t).2.2)∈F ∧
          (y,gridValue (supportGrid g) (p t).2.1,(p t).2.2)∈F then 1 else 0))/B else 0)) := by
    by_cases h:x=y
    · simp [h]
    · simp [h,←Finset.mul_sum]
      ring
  simp_rw [hc,Finset.sum_neg_distrib,←Finset.mul_sum]
  simp only [div_eq_mul_inv]
  ring
end SharpSparseBases.Algorithm.Binary.GridJobs
