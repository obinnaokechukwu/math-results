module
public import SharpSparseBases.AlgorithmMachineTwoTableRead
public import SharpSparseBases.AlgorithmMachineTwoSourceRow

/-! Literal source table row-major encoding and actual selected row. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableRead
open Turing
open ConditionalTM2 (Ticks)
def sourceRows {N R r:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):List (List Bool):=
  List.ofFn fun x=>PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle)

theorem encoded_source {N R r:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (x:Fin R):
    ∃ t,Ticks (TM2.step machine) t (input x.val (sourceRows T))
      (output (sourceRows T) (PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle))) :=by
  let rs:=sourceRows T
  have hx:x.val<rs.length:=by simp [rs,sourceRows]
  let pre:=rs.take x.val
  let tail:=rs.drop (x.val+1)
  have hp:pre.length=x.val:=by simp [pre,rs,sourceRows]
  have he:rs=pre++rs[x.val]::tail:=by rw [←List.drop_eq_getElem_cons hx];exact (List.take_append_drop _ _).symm
  have hv:rs[x.val]=PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle):=by simp [rs,sourceRows]
  have h:=encoded_split pre rs[x.val] tail
  rw [←he,hp,hv] at h
  exact ⟨_,h⟩


theorem row_record_length (row:List Bool):(rowRecord row).length=2*row.length+3:=by
  simp [rowRecord,CompactBounds.record_length]
theorem skip_length (pre:List (List Bool)):skipPrice pre=(pre.flatMap rowRecord).length+pre.length:=by
  induction pre with
  | nil=>rfl
  | cons row pre ih=>
    simp only [skipPrice,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,row_record_length] at *
    omega
theorem row_count_bound (rows:List (List Bool)):rows.length≤(rows.flatMap rowRecord).length:=by
  induction rows with
  | nil=>simp
  | cons row rows ih=>simp [row_record_length] at *;omega
theorem lookup_price (pre:List (List Bool)) (row:List Bool) (tail:List (List Bool)):
    price pre row≤3*(tableWire (pre++row::tail)).length+5:=by
  have h:=row_count_bound pre
  simp [price,skip_length,tableWire,row_record_length,List.flatMap_append,List.length_append]
  omega
theorem encoded_source_bounded {N R r:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (x:Fin R):
    ∃ t≤3*(tableWire (sourceRows T)).length+5,Ticks (TM2.step machine) t (input x.val (sourceRows T))
      (output (sourceRows T) (PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle))) :=by
  let rs:=sourceRows T
  have hx:x.val<rs.length:=by simp [rs,sourceRows]
  let pre:=rs.take x.val
  let tail:=rs.drop (x.val+1)
  have hp:pre.length=x.val:=by simp [pre,rs,sourceRows]
  have he:rs=pre++rs[x.val]::tail:=by rw [←List.drop_eq_getElem_cons hx];exact (List.take_append_drop _ _).symm
  have hv:rs[x.val]=PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle):=by simp [rs,sourceRows]
  have h:=encoded_split pre rs[x.val] tail
  have hb:=lookup_price pre rs[x.val] tail
  rw [←he] at h hb
  rw [hp,hv] at h
  rw [hv] at hb
  exact ⟨_,hb,h⟩
end SharpSparseBases.Algorithm.Binary.TwoTableRead
