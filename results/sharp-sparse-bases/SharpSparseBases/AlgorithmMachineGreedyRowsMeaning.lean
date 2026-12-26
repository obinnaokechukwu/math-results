module
public import SharpSparseBases.AlgorithmMachineGreedyRows
public import SharpSparseBases.AlgorithmMachineRowCoverMeaning
public import Mathlib.Data.List.OfFn
import all SharpSparseBases.WeightedGreedy
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! Exact source semantics of the complete actual row-selection scan:
the original dense I/marked tables in canonical row-major order;
literal source rowCover; actual greedyRowScan first row order and
selected bitmap. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyRows
open WeightedGreedy
open Turing
open ConditionalTM2 (Ticks)
def sourceBlock {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x:Fin R):Block :=
  (DenseRowRead.rowBits (I x),List.ofFn fun c=>DenseRowRead.rowBits (markColumns (I x) (marks x) c))
def sourceBlocks {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):List Block:=
  List.ofFn (sourceBlock I marks)
theorem source_flatI {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    flatI (sourceBlocks I marks)=DenseRowRead.dense I := by
  simp only [flatI,sourceBlocks,DenseRowRead.dense,List.map_ofFn];rfl
theorem source_flatM {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    flatM (sourceBlocks I marks)=DenseRowRead.markedDense I marks := by
  unfold flatM sourceBlocks DenseRowRead.markedDense DenseRowRead.dense
  rw [List.map_ofFn,List.ofFn_mul]
  congr 1
  congr 1
  congr 1
  funext x
  change List.ofFn (fun c:Fin C=>DenseRowRead.rowBits (markColumns (I x) (marks x) c))=List.ofFn _
  apply congrArg (fun f:Fin C→List Bool=>List.ofFn f)
  funext c
  have he:(⟨x.val*C+c.val,by
    have h:c.val<C:=c.isLt
    have h':(x.val+1)*C≤R*C:=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at h';omega⟩ : Fin (R*C))=
      (finProdFinEquiv : Fin R×Fin C≃Fin (R*C)) (x,c) := by apply Fin.ext; simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp [DenseRowRead.marked]
theorem source_shape {R C N:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    ∀ b∈sourceBlocks I marks,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N := by
  intro b hb
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hb
  refine ⟨DenseRowRead.row_length _,by simp [sourceBlock],?_⟩
  intro m hm;obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hm
  exact DenseRowRead.row_length _
theorem source_rowMask {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N b) (x:Fin R):
    rowMask (Bitmap.mask (Finset.univ.image Y)) (sourceBlock I marks x).1 (sourceBlock I marks x).2=
      Bitmap.mask (rowCover (I x) (marks x) Y) := by
  unfold rowMask sourceBlock Bitmap.mask
  rw [List.map_ofFn]
  congr
  funext c
  exact RowCoverIntersect.source_hit (I x) (marks x) Y c

private theorem covered_insert {X A:Type} [DecidableEq X] [DecidableEq A]
    (cover:X→Finset A) (S:Finset X) (x:X):
    coveredRows cover (insert x S)=cover x∪coveredRows cover S:=by simp [coveredRows,Finset.biUnion_insert]
theorem greedy_subset {X A:Type} [DecidableEq X] [DecidableEq A]
    (cover:X→Finset A) (t:ℚ) (xs:List X) (S:Finset X):
    greedyRowScan cover t xs S⊆S∪xs.toFinset := by
  induction xs generalizing S with
  | nil=>simp [greedyRowScan]
  | cons x xs ih=>
    rw [greedyRowScan]
    split
    · exact (ih (insert x S)).trans (by intro a ha;simp_all [Finset.mem_union,Finset.mem_insert] )
    · exact (ih S).trans (by intro a ha;simp_all [Finset.mem_union] )
theorem scan_source {X:Type} [DecidableEq X] {C:ℕ} (cover:X→Finset (Fin C))
    (selected:List Bool) (block:X→Block)
    (hcover:∀ x,rowMask selected (block x).1 (block x).2=Bitmap.mask (cover x))
    (t:ℕ) (xs:List X) (S:Finset X) (hnd:xs.Nodup)
    (hdisj:∀ x∈xs,x∉S):
    let U:=greedyRowScan cover (t:ℚ) xs S
    scan selected t (Bitmap.mask (coveredRows cover S)) (xs.map block)=
      (Bitmap.mask (coveredRows cover U),xs.map (fun x=>decide (x∈U))) := by
  induction xs generalizing S with
  | nil=>rfl
  | cons x xs ih=>
    intro U
    have hN:xs.Nodup:= (List.nodup_cons.mp hnd).2
    have hx:x∉xs:=(List.nodup_cons.mp hnd).1
    have hxs:=fun y hy=>hdisj y (List.mem_cons_of_mem _ hy)
    have hxS:=hdisj x (by simp)
    have hrow:=hcover x
    have he:selectedNow t (Bitmap.mask (cover x)) (Bitmap.mask (coveredRows cover S)) =
      decide (t≤(cover x\coveredRows cover S).card):=by simp [selectedNow,GreedyMaskStep.added_mask]
    by_cases h:t≤(cover x\coveredRows cover S).card
    · have hQ:(t:ℚ)≤((cover x\coveredRows cover S).card:ℚ):=by exact_mod_cast h
      have hS:∀ y∈xs,y∉insert x S:=by
        intro y hy
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun he=>hx (he ▸ hy),hxs y hy⟩
      have ho:x∈greedyRowScan cover (t:ℚ) xs (insert x S):=
        (greedyRowScan_mono cover _ xs _) (by simp)
      have hu:U=greedyRowScan cover (t:ℚ) xs (insert x S):=by
        unfold U; simp [greedyRowScan,hQ]
      have hc':selectedCovered t (Bitmap.mask (cover x)) (Bitmap.mask (coveredRows cover S))=
          Bitmap.mask (coveredRows cover (insert x S)):=by
        unfold selectedCovered
        rw [he]
        simp [h,GreedyMaskStep.merged_mask,covered_insert]
      have hi:=ih (insert x S) hN hS
      dsimp only at hi
      rw [hu,List.map_cons,scan,hrow]
      dsimp only
      rw [he,hc',hi]
      simp [h,ho]
    · have hQ:¬(t:ℚ)≤((cover x\coveredRows cover S).card:ℚ):=by exact_mod_cast h
      have ho:x∉greedyRowScan cover (t:ℚ) xs S:=by
        intro hx'
        have hh:=greedy_subset cover (t:ℚ) xs S hx'
        simp [hx,hxS] at hh
      have hu:U=greedyRowScan cover (t:ℚ) xs S:=by
        unfold U;simp [greedyRowScan,hQ]
      have hc':selectedCovered t (Bitmap.mask (cover x)) (Bitmap.mask (coveredRows cover S))=
          Bitmap.mask (coveredRows cover S):=by unfold selectedCovered;rw [he];simp [h]
      have hi:=ih S hN hxs
      dsimp only at hi
      rw [hu,List.map_cons,scan,hrow]
      dsimp only
      rw [he,hc',hi]
      simp [h,ho]

end SharpSparseBases.Algorithm.Binary.GreedyRows
