module
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop
open SharpSparseBases.Algorithm WeightedGreedy
open Turing ConditionalTM2
theorem onehot_exact {N:ℕ} (y:Fin N):AxisOneHot.oneHot y.val (N-y.val-1)=Bitmap.mask ({y}:Finset (Fin N)):=by
  unfold AxisOneHot.oneHot Bitmap.mask
  apply List.ext_getElem (by simp;have :=y.isLt;omega)
  intro k h1 h2
  have hk:k<N:=by simpa using h2
  have hY:y.val<N:=y.isLt
  rw [List.getElem_ofFn]
  have H:(⟨k,hk⟩:Fin N)=y↔k=y.val:=Fin.ext_iff
  simp only [Finset.mem_singleton,H]
  have hA:(List.replicate y.val false++[true]++List.replicate (N-y.val-1) false)=
    List.replicate y.val false++(true::List.replicate (N-y.val-1) false):=by simp [List.append_assoc]
  simp only [hA]
  by_cases hl:k<y.val
  · rw [List.getElem_append_left (by simpa using hl),List.getElem_replicate]
    simp [show k≠y.val by omega]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hl)]
    by_cases he:k=y.val
    · subst k;simp
    · have H:k-y.val=(k-y.val-1)+1:=by omega
      simp only [List.length_replicate]
      simp [List.getElem_cons,show k-y.val≠0 by omega,he]

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem canonicalOrder_complete (order:∀i,List (Z i)) (ho:∀i z,z∈order i):
    ∀q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order:=by
  intro q
  cases q with
  | inl x=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
  | inr q=>cases q with
    | inr y=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
    | inl a=>
      rcases a with ⟨i,z⟩
      simp [GreedyBox.canonicalOrder,List.mem_ofFn,List.mem_flatten,List.mem_map,ho]

theorem columnWord_exact (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (rows:Finset (Fin R)) (z:GridTuple Z) (y:Fin N):
    columnWord N y.val (Bitmap.mask rows) (GreedyBox.middleMask order (fun i=>{z i}))
        (Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence)=Bitmap.mask (pivotColumnMarks E z rows y):=by
  unfold columnWord
  rw [onehot_exact y]
  have hmask:=GreedyBox.boxMask_order order (PivotMarkRead.columnBox rows z y)
  change Recount.sourceRow (GreedyBox.canonicalOrder order) (PivotMarkRead.columnBox rows z y)=
    Bitmap.mask rows++GreedyBox.middleMask order (fun i=>{z i})++Bitmap.mask ({y}:Finset (Fin N)) at hmask
  rw [←hmask,Recount.sourceMarks _ (canonicalOrder_complete order ho) _ E incidence hinc,PivotMarkRead.marks_exact]

theorem encoded_source_columns (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (rows:Finset (Fin R)) (z:GridTuple Z) (hN:0<N):
    let r:=Bitmap.mask rows
    let m:=GreedyBox.middleMask order (fun i=>{z i})
    let cs:=Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence
    ∃n≤N*price N r.length m.length cs+N*(7*cs.length+11)+3,
      Ticks (TM2.step machine) n
      (cfg (some (.step (.hot (.read true)))) none 0 (N-1) r m (Recount.recountWire cs) [false] [false])
      (cfg none (some false) (N-1) 0 r m (Recount.recountWire cs) []
        (TrialList.queueWire (List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y)))):=by
  intro r m cs
  let y:Fin N:=⟨0,hN⟩
  have hv:=Recount.sourceRequest_valid (GreedyBox.canonicalOrder order) (canonicalOrder_complete order ho)
    (PivotMarkRead.columnBox rows z y) incidence
  have hmask:=GreedyBox.boxMask_order order (PivotMarkRead.columnBox rows z y)
  have hlen:(Recount.sourceRow (GreedyBox.canonicalOrder order) (PivotMarkRead.columnBox rows z y)).length=r.length+m.length+N:=by
    rw [hmask]
    change (r++m++Bitmap.mask ({y}:Finset (Fin N))).length=r.length+m.length+N
    simp [Bitmap.mask,Nat.add_assoc]
  rw [hlen] at hv
  obtain ⟨n,hn,h⟩:=encoded_all_columns N hN r m cs hv
  have he:wordsFrom N 0 N r m cs=List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y):=by
    apply List.ext_getElem (by simp [wordsFrom])
    intro k hk hl
    rw [List.getElem_ofFn]
    have H:k<N:=by simpa using hl
    change ((List.range' 0 N).map (fun j=>columnWord N j r m cs))[k]'(by simp;exact H)=_
    rw [List.getElem_map,List.getElem_range']
    simpa [r,m,cs] using columnWord_exact order ho E incidence hinc rows z ⟨k,H⟩
  rw [he] at h
  exact ⟨n,hn,h⟩
end SharpSparseBases.Algorithm.Binary.PivotColumnMarkLoop
