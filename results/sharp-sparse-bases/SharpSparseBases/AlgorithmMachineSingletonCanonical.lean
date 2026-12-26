module
public import SharpSparseBases.AlgorithmMachineAdaptiveSingletonAlias
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingletonSourceOrder
open SharpSparseBases.Algorithm WeightedGreedy
open ClassGridDenseAxes GridChosenSource RawSmallSource
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
noncomputable def rankEquiv (order:∀i,List (Z i)) (ho:∀i (z:Z i),z∈order i) (hd:∀i,(order i).Nodup) (i:Fin d):
    Z i≃Fin (order i).length:=
  (Equiv.ofBijective (fun j:Fin (order i).length=>(order i).get j) (by
    constructor
    · intro a b he
      apply Fin.ext
      have ha:= (hd i).idxOf_getElem a.val a.isLt
      have hb:= (hd i).idxOf_getElem b.val b.isLt
      rw [show (order i)[a.val]'a.isLt=(order i)[b.val]'b.isLt from he] at ha
      exact ha.symm.trans hb
    · intro z
      obtain ⟨j,hj⟩:=List.mem_iff_get.mp (ho i z)
      exact ⟨j,hj⟩)).symm

omit [∀i,Fintype (Z i)] in
theorem rank_order (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hd:∀i,(order i).Nodup):
    (fun i=>List.ofFn (rankEquiv order ho hd i).symm)=order:=by
  funext i
  apply List.ext_getElem (by simp)
  intro j hj h'
  rw [List.getElem_ofFn]
  rfl

omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem canonical_rad (order:∀i,List (Z i)):
    ClassRawHandoff.reversed (axisSizes R N order)=rad R N (fun i=>(order i).length):=by
  funext i
  change axisSizes R N order i.rev=axisSize R N (fun i=>(order i).length) (axisOrder d i.rev)
  generalize i.rev=j
  refine Fin.cases ?_ (fun k=>?_) j
  · rfl
  · refine Fin.lastCases ?_ (fun i=>?_) k
    · rw [order_last]
      simp only [axisSize,axisSizes,Fin.cases_succ,Fin.lastCases_last]
    · simp [axisSizes,axisSize,Fin.lastCases]

omit [∀i,Fintype (Z i)] in
theorem canonical_labels (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hd:∀i,(order i).Nodup):
    ClassDense.blockOrder (rad R N (fun i=>(order i).length)) (ClassGridDenseAxes.labels (rankEquiv order ho hd))=
      GreedyBox.canonicalOrder (R:=R) (N:=N) order:=by
  rw [class_block_order]
  unfold GreedyBox.canonicalOrder
  rw [List.ofFn_succ,List.flatten_cons,List.ofFn_succ_last,List.flatten_append]
  have hm (i:Fin d):GridChosenSource.labels (rankEquiv order ho hd) (R:=R) (N:=N) i.castSucc.succ=
      (order i).map (fun z=>Sum.inr (Sum.inl ⟨i,z⟩)):=by
    have H:=congrFun (rank_order order ho hd) i
    rw [←H,List.map_ofFn]
    simp [GridChosenSource.labels,Function.comp_def]
  have hr:GridChosenSource.labels (rankEquiv order ho hd) (R:=R) (N:=N) 0=List.ofFn (fun x:Fin R=>Sum.inl x):=rfl
  have hl:GridChosenSource.labels (rankEquiv order ho hd) (R:=R) (N:=N) (Fin.last d).succ=
      List.ofFn (fun y:Fin N=>Sum.inr (Sum.inr y)):=by simp [GridChosenSource.labels]
  simp only [hr,hl,hm,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
end SharpSparseBases.Algorithm.Binary.SingletonSourceOrder
