module
public import SharpSparseBases.AlgorithmMachineDescriptorMask
public import SharpSparseBases.AlgorithmMachineTokenTagStream

/-! Logical exactness of physical source descriptor row and token
lookup. Column rank lookup in a literal row equals actual finset
membership, and pair force compares the true coordinate positions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TokenTagStream
open SharpSparseBases.Algorithm WeightedGreedy

def descriptorKind {R C N B : ℕ} (m : Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N):WeightedTagSource.Kind B N:=
  match m with
  | .hit=>.hit (I x)
  | .pair=>.pair (I x) i j a d
  | .paired=>.paired (I x) (markColumns (I x) (marks x) c) (I y) (markColumns (I y) (marks y) c)
def descMode : Mode→DescriptorMask.Mode | .paired=>.paired | _=>.plain

def actualRows {R C N : ℕ} (m : Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) : Fin 4→List Bool:=
  fun k=>DescriptorMask.sourceRow (descMode m) k I marks x y c

theorem row_value {N : ℕ} (I : Finset (Fin N)) (z : Fin N):
    (DenseRowRead.rowBits I)[z.val]?.getD false=decide (z∈I) := by
  simp [DenseRowRead.rowBits,z.isLt]

set_option linter.unusedSimpArgs false in
theorem tag_source {R C N B : ℕ} (m : Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (t : ColumnToken B N) :
    tagAt m t.1.val t.2.val i.val j.val a.val d.val (actualRows m I marks x y c)=
      WeightedTagSource.tag (descriptorKind m I marks x y c i j a d) t := by
  cases m with
  | hit=>simp [tagAt,tagMode,TokenTag.tag,TokenTag.readValue,actualRows,DescriptorMask.sourceRow,DescriptorMask.rowIndex,DescriptorMask.side,DescriptorMask.isMarked,descMode,descriptorKind,WeightedTagSource.tag,row_value]
  | pair=>
    simp [tagAt,tagMode,TokenTag.tag,TokenTag.readValue,actualRows,DescriptorMask.sourceRow,DescriptorMask.rowIndex,DescriptorMask.side,DescriptorMask.isMarked,descMode,descriptorKind,WeightedTagSource.tag,row_value,Fin.val_inj]
    exact Bool.and_comm _ _
  | paired=>simp [tagAt,tagMode,TokenTag.tag,TokenTag.readValue,actualRows,DescriptorMask.sourceRow,DescriptorMask.rowIndex,DescriptorMask.side,DescriptorMask.isMarked,descMode,descriptorKind,WeightedTagSource.tag,row_value]

def orderedSupports {B N : ℕ} (p : ℕ):List (List (ColumnToken B N))→Prop
 | []=>True
 | cs::ss=>(∀ t∈cs,t.1.val=p) ∧ orderedSupports (p+1) ss

theorem tags_source {R C N B : ℕ} (m : Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (p : ℕ) (ss : List (List (ColumnToken B N))) (hp:orderedSupports p ss):
    tagsAt m p i.val j.val a.val d.val (actualRows m I marks x y c) (ss.map (List.map (fun t=>t.2.val)))=
      ss.map (List.map (WeightedTagSource.tag (descriptorKind m I marks x y c i j a d))) := by
  induction ss generalizing p with
  | nil=>rfl
  | cons cs ss ih=>
    simp only [orderedSupports] at hp
    simp only [List.map_cons,tagsAt,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro t ht
      simp only [Function.comp_apply]
      rw [←hp.1 t ht]
      exact tag_source m I marks x y c i j a d t
    · exact ih (p+1) hp.2
end SharpSparseBases.Algorithm.Binary.TokenTagStream
