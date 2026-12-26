module
public import SharpSparseBases.AlgorithmMachineTwoSourceClock
public import SharpSparseBases.AlgorithmTwoRational

/-! A uniform polynomial clock for the actual one/paired raw source
row descriptor controller, in explicit dimensions and word width. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSourceClock
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoColumnSource TwoSourceRow
variable {N p r:ℕ}
def rowBound (N r p w:ℕ):ℕ :=
  p*(4*N+2*p+5)+2+2*(5*(r*(N+2)+1)+r*(4*N+6)+3*N+16)+N*((2*w+4)*p+7*w+48)+10
theorem first_row_bounded (w:ℕ) (pre:Fin p→Fin N) (v:Fin r→Fin N) (a:Fin r)
    (hf:∀ j,occurrenceCount pre j<2^w):
    ∃ t≤rowBound N r p w,Ticks (TM2.step (machine false)) t (sourceInput false w pre v v a)
      (final false w (TwoFactorRows.rowsWire w (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow v a)))):=by
  let hO:=histOut N (ranks pre)
  let xI:=(TwoRowMasks.input (ranks v) a.val N).stk
  let xO:=rowOutput v a
  let noneY:TwoRowMasks.Bank→List Bool:=fun _=>[]
  let cI:=ready false w
  let cs:=firstColumns (occurrenceCount pre) v a
  have h₁:=hist_run false N (ranks pre) (ranks_mem pre) xI noneY cI
  have h₂:TM2.step (machine false) ⟨some .resetX,some false,owners hO xI noneY cI⟩=
    some ⟨some (.mask false (.copy .take)),none,owners hO xI noneY cI⟩:=rfl
  obtain ⟨t,ht,h₃⟩:=source_mask_run false false v a hO noneY cI
  have h₄:TM2.step (machine false) ⟨some .resetColumns,none,owners hO xO noneY cI⟩=
    some (columnState false w cs hO xO noneY):=rfl
  have hc:∀ c∈cs,c.n<2^w:=by
    intro c hc;unfold cs firstColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact hf j
  have hH:hO=PrefixHistogram.owners [] [] (TwoColumnRows.countWire cs) []:=by
    rw [show hO=histOut N (ranks pre) from rfl,source_hist_eq,first_counts]
  have hX:xO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ax)).stk (cs.map TwoColumnRows.Column.tx):=by
    have h:=first_masks (occurrenceCount pre) v a
    have hx:=congrFun h TwoKindRead.Bank.anyX
    have ht:=congrFun h TwoKindRead.Bank.targetX
    change cs.map TwoColumnRows.Column.ax=TwoRowMasks.anyMask (ranks v) N at hx
    change cs.map TwoColumnRows.Column.tx=TwoRowMasks.targetMask (v a).val N at ht
    rw [hx,ht];rfl
  have hY:noneY=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output []).stk []:=by
    funext q;cases q with
    | any q=>cases q with
      | prefixWire=>rfl
      | set q=>cases q <;> rfl
    | _=>rfl
  have h₅:=col_run false w cs hc hO xO noneY hH hX hY
  have hT:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) h₅
  rw [show cs.map (TwoColumnRows.Column.spec false)=_ from first_specs (occurrenceCount pre) v a] at hT
  have hhist:=source_histogram_clock pre
  have hm:=mask_clock v a
  have hcount:∀ c∈cs,c.n≤p:=by
    intro c hc;unfold cs firstColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact occurrenceCount_le_prefix pre j
  have hcol:=columns_clock false w p cs hcount
  have hlen:cs.length=N:=by simp [cs,firstColumns]
  rw [hlen] at hcol
  refine ⟨_,?_,hT⟩
  unfold rowBound
  omega


theorem pair_row_bounded (w:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (a:Fin r)
    (hf:∀ j,occurrenceCount pre j<2^w):
    ∃ t≤rowBound N r p w,Ticks (TM2.step (machine true)) t (sourceInput true w pre x y a)
      (final true w (TwoFactorRows.rowsWire w (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow x a) (columnKindOfRow y a)))):=by
  let hO:=histOut N (ranks pre)
  let xI:=(TwoRowMasks.input (ranks x) a.val N).stk
  let yI:=(TwoRowMasks.input (ranks y) a.val N).stk
  let xO:=rowOutput x a
  let yO:=rowOutput y a
  let cI:=ready true w
  let cs:=pairColumns (occurrenceCount pre) x y a
  have h₁:=hist_run true N (ranks pre) (ranks_mem pre) xI yI cI
  have h₂:TM2.step (machine true) ⟨some .resetX,some false,owners hO xI yI cI⟩=
    some ⟨some (.mask false (.copy .take)),none,owners hO xI yI cI⟩:=rfl
  obtain ⟨t,ht,h₃⟩:=source_mask_run true false x a hO yI cI
  have h₄:TM2.step (machine true) ⟨some .resetY,none,owners hO xO yI cI⟩=
    some ⟨some (.mask true (.copy .take)),none,owners hO xO yI cI⟩:=rfl
  obtain ⟨t',ht',h₅⟩:=source_mask_run true true y a hO xO cI
  have h₆:TM2.step (machine true) ⟨some .resetColumns,none,owners hO xO yO cI⟩=
    some (columnState true w cs hO xO yO):=rfl
  have hc:∀ c∈cs,c.n<2^w:=by
    intro c hc;unfold cs pairColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact hf j
  have hH:hO=PrefixHistogram.owners [] [] (TwoColumnRows.countWire cs) []:=by
    rw [show hO=histOut N (ranks pre) from rfl,source_hist_eq,pair_counts]
  have h:=pair_masks (occurrenceCount pre) x y a
  have hX:xO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ax)).stk (cs.map TwoColumnRows.Column.tx):=by
    have hx:=congrFun h TwoKindRead.Bank.anyX
    have ht:=congrFun h TwoKindRead.Bank.targetX
    change cs.map TwoColumnRows.Column.ax=TwoRowMasks.anyMask (ranks x) N at hx
    change cs.map TwoColumnRows.Column.tx=TwoRowMasks.targetMask (x a).val N at ht
    rw [hx,ht];rfl
  have hY:yO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ay)).stk (cs.map TwoColumnRows.Column.ty):=by
    have hy:=congrFun h TwoKindRead.Bank.anyY
    have ht:=congrFun h TwoKindRead.Bank.targetY
    change cs.map TwoColumnRows.Column.ay=TwoRowMasks.anyMask (ranks y) N at hy
    change cs.map TwoColumnRows.Column.ty=TwoRowMasks.targetMask (y a).val N at ht
    rw [hy,ht];rfl
  have h₇:=col_run true w cs hc hO xO yO hH hX hY
  have hT:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) h₅) (ticks_one h₆)) h₇
  rw [show cs.map (TwoColumnRows.Column.spec true)=_ from pair_specs (occurrenceCount pre) x y a] at hT
  have hhist:=source_histogram_clock pre
  have hm:=mask_clock x a
  have hm':=mask_clock y a
  have hcount:∀ c∈cs,c.n≤p:=by
    intro c hc;unfold cs pairColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact occurrenceCount_le_prefix pre j
  have hcol:=columns_clock true w p cs hcount
  have hlen:cs.length=N:=by simp [cs,pairColumns]
  rw [hlen] at hcol
  refine ⟨_,?_,hT⟩
  unfold rowBound
  omega

end SharpSparseBases.Algorithm.Binary.TwoSourceClock
