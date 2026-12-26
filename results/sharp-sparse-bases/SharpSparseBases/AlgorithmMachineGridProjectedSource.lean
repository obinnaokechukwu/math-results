module
public import SharpSparseBases.AlgorithmMachineGridProjectedRow
public import SharpSparseBases.AlgorithmMachineGridProjectionMeaning
public import SharpSparseBases.AlgorithmMachineGridRowTrimSource
public import SharpSparseBases.WeightedGridBridge

/-! Actual projected row source endpoint: raw class F sites and all
original mark bits, not selected or masked bits, feed the physical
retain/trim/gate/OR controller. The output row and mark words equal
the manuscript's genuine GridRowColumns and GridMarkedColumns. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedRow
open Turing ConditionalTM2 SharpSparseBases.Algorithm WeightedGreedy
open GridProjectionMeaning

theorem decode_cons {α:Type} (x:α) (xs:List α) (b:Bool) (bs:List Bool):
    GridTrimMask.decode (x::xs) (b::bs)=if b then x::GridTrimMask.decode xs bs else GridTrimMask.decode xs bs := by cases b <;> rfl

theorem decode_subset {α:Type} (order:List α) (bits:List Bool):∀ z∈GridTrimMask.decode order bits,z∈order := by
  induction order generalizing bits with
  | nil=>simp [GridTrimMask.decode]
  | cons x xs ih=>
    cases bits with
    | nil=>simp [GridTrimMask.decode]
    | cons b bs=>
      rw [decode_cons]
      cases b with
      | false=>simp only [Bool.false_eq_true,ite_false,List.mem_cons];intro z hz;exact Or.inr (ih bs z hz)
      | true=>
        simp only [ite_true,List.mem_cons]
        intro z hz
        rcases hz with rfl|hz
        · exact Or.inl rfl
        · exact Or.inr (ih bs z hz)

theorem decode_mask {α:Type} [DecidableEq α] (order:List α) (bits:List Bool) (hd:order.Nodup) (hl:bits.length=order.length):
    bits=order.map (fun x=>decide (x∈GridTrimMask.decode order bits)) := by
  induction order generalizing bits with
  | nil=>have h:bits=[]:=List.length_eq_zero_iff.mp (by simpa using hl);subst bits;rfl
  | cons x xs ih=>
    cases bits with
    | nil=>simp at hl
    | cons b bs=>
      have hn:xs.Nodup:=(List.nodup_cons.mp hd).2
      have hxn:x∉xs:=(List.nodup_cons.mp hd).1
      have hl':bs.length=xs.length:=by simpa using hl
      have hxt:x∉GridTrimMask.decode xs bs:=fun h=>hxn (decode_subset xs bs x h)
      have hh:=ih bs hn hl'
      cases b with
      | false=>
        rw [decode_cons]
        simp only [Bool.false_eq_true,ite_false,List.map_cons,hxt,decide_false,List.cons.injEq,true_and]
        exact hh
      | true=>
        rw [decode_cons]
        simp only [ite_true,List.map_cons,List.mem_cons,true_or,decide_true,List.cons.injEq,true_and]
        calc
          bs = xs.map (fun y=>decide (y∈GridTrimMask.decode xs bs)) := hh
          _ = xs.map (fun y=>decide (y=x∨y∈GridTrimMask.decode xs bs)) := by
            apply List.map_congr_left
            intro y hy
            have hxy:y≠x:=fun e=>hxn (e ▸ hy)
            simp [hxy]

variable {d R N C : ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
def sourceBlocks {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):List (List (Bool×List Bool)):=
  (enumIndex b).map fun p=>List.ofFn fun y:Fin N=>(decide ((p,y)∈G.sites x),List.ofFn fun c:Fin C=>decide ((x,gridValue g p,y)∈E c))
omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem source_i {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    iBlocks (sourceBlocks E G x)=selectedBlocks G x := by
  simp [iBlocks,sourceBlocks,selectedBlocks,List.map_map,List.map_ofFn,Function.comp_def]
omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem source_m {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    mBlocks (sourceBlocks E G x)=markBlocks E G x := by
  simp only [mBlocks,sourceBlocks,markBlocks,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p hp
  rw [←product_flatten (fun (y:Fin N) (c:Fin C)=>decide ((p,y)∈G.sites x ∧ (x,gridValue g p,y)∈E c))]
  unfold GridMaskMarks.masked
  rw [List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext y
  simp [List.map_ofFn,Function.comp_def]

def rawOriginalMarks (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R):List Bool:=
  (siteOrder b N).flatMap fun p=>List.ofFn fun c:Fin C=>decide ((x,gridValue g p.1,p.2)∈E c)
omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem source_raw_marks {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g) (x:Fin R):
    rawMarkWire (sourceBlocks E G x)=rawOriginalMarks E g x := by
  unfold rawOriginalMarks rawMarkWire sourceBlocks siteOrder
  rw [List.flatMap_map,List.flatMap_assoc]
  simp [List.flatMap_def,List.map_ofFn,Function.comp_def]

set_option linter.unusedSimpArgs false in
omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem trimmed_exact (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R) (T:ℕ):
    let G:=trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) (siteOrder b N) T
    GridTrimMask.mask T (GridRetainMask.retainBlocks (GridRetainMask.tokens N) (GridRowTrimJoin.rawRows F g x))=(selectedBlocks G x).flatten := by
  intro G
  let raw:=GridRowTrimJoin.rawRows F g x
  let retained:=GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw
  let trimmed:=GridTrimMask.mask T retained
  let order:=siteOrder b N
  have hlen:trimmed.length=order.length:=by
    unfold trimmed
    simp only [GridTrimMask.mask,List.length_map,GridTrimMask.mask_length]
    rw [show retained=order.map (fun p=>decide (p∈(retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g).sites x)) from GridRowTrimJoin.retained_mask_source F g x]
    simp
  have hd:=decode_mask order trimmed (siteOrder_nodup b N) hlen
  have he:(GridTrimMask.decode order trimmed).toFinset=G.sites x:=GridRowTrimJoin.trimmed_mask_source F g x T
  change trimmed=(selectedBlocks G x).flatten
  rw [hd]
  have hmap:order.map (fun x=>decide (x∈GridTrimMask.decode order trimmed))=order.map (fun p=>decide (p∈G.sites x)):=by
    apply List.map_congr_left
    intro p hp
    rw [←he]
    simp
  rw [hmap]
  simp [order,siteOrder,selectedBlocks,List.map_ofFn,Function.comp_def,List.flatMap_def]

set_option linter.unusedSimpArgs false in
omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem encoded_source_row (hN:0<N) (hC:0<C) (hb:∀ i,0<b i)
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (x:Fin R) (T:ℕ):
    let G:=trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) (siteOrder b N) T
    let blocks:=sourceBlocks E G x
    let raw:=GridRowTrimJoin.rawRows F g x
    ∃ n≤price N C T raw blocks,∃ out:Cfg,Ticks (TM2.step machine) n (input N C T raw blocks) out ∧ out.l=none ∧ out.var=none ∧
      out.stk (.foldI .out)=List.ofFn (fun y:Fin N=>decide (y∈GridRowColumns G x)) ∧
      out.stk (.foldM .out)=List.ofFn (fun z:Fin (N*C)=>let v:Fin N×Fin C:=finProdFinEquiv.symm z;decide (v.1∈GridMarkedColumns E G x v.2)) := by
  intro G blocks raw
  have hn:enumIndex b≠[]:=by
    let p:GridIndex b:=fun i=>⟨0,hb i⟩
    intro he
    have h:=enumIndex_complete b p
    rw [he] at h
    simp at h
  have hraw:∀r∈raw,r.length=N:=by
    intro r hr
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
    simp
  have hblocks:∀xs∈blocks,xs.length=N:=by
    intro xs hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    simp
  have hmarks:∀xs∈blocks,∀z∈xs,z.2.length=C:=by
    intro xs hx v hv
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    obtain ⟨y,rfl⟩:=List.mem_ofFn.mp hv
    simp
  obtain ⟨n,hnn,out,ht,hl,hv,hi,hm⟩:=encoded N C T hN hC raw blocks hraw
    (by simpa [raw,GridRowTrimJoin.rawRows] using hn) hblocks
    (by simpa [blocks,sourceBlocks] using hn) hmarks (by
       rw [source_i]
       exact (trimmed_exact F g x T).symm)
  refine ⟨n,hnn,out,ht,hl,hv,?_,?_⟩
  · rw [hi,source_i,selected_fold]
  · rw [hm,source_m,marked_fold]

end SharpSparseBases.Algorithm.Binary.GridProjectedRow
