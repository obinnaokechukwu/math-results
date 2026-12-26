module
public import SharpSparseBases.AlgorithmMachineTwoFixedRowCore

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFixedRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
variable {N R r:ℕ}
def table (T:TwoTable R r N):List Bool:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
def ranks (T:TwoTable R r N) (x:Fin R):List Bool:=
  PrefixRankAppend.wire (List.ofFn fun a:Fin r=>(T.F x a emptyMiddle).val)
theorem ranks_eq (T:TwoTable R r N) (x:Fin R):
    ranks T x=PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle):=by
  unfold ranks TwoColumnSource.ranks
  rw [List.map_ofFn]
  rfl
set_option linter.unusedSimpArgs false in
theorem read_stage (T:TwoTable R r N) (x:Fin R):
    let ix:=List.replicate x.val false
    let zero:=List.replicate R false
    ∃ n≤3*(table T).length+5,
      Ticks (TM2.step machine) n (cfg (some (.read .next)) ix zero ix (table T) [] ix zero)
      (cfg (some (.set .index)) ix zero [] (table T) (ranks T x) ix zero):=by
  intro ix zero
  obtain ⟨n,hn,h⟩:=TwoTableRead.encoded_source_bounded T x
  refine ⟨n,hn,?_⟩
  apply stage readLayout Phase.read (.set .index) TwoTableRead.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (TwoTableRead.owners ix (table T) [] [] j).map id=_
    rw [List.map_id]
    rfl
  · funext j
    change (TwoTableRead.owners [] (table T) [] (ranks T x) j).map id=_
    rw [List.map_id,ranks_eq]
    rfl
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
set_option linter.unusedSimpArgs false in
theorem set_stage (T:TwoTable R r N) (x:Fin R):
    let ix:=List.replicate x.val false
    let zero:=List.replicate R false
    Ticks (TM2.step machine) (3*x.val+4)
      (cfg (some (.set .index)) ix zero [] (table T) (ranks T x) ix zero)
      (cfg (some .done) ix zero [] (table T) (ranks T x) [] (Bitmap.mask ({x}:Finset (Fin R)))):=by
  intro ix zero
  have h:=MaskRankSet.encoded zero x.val (by simp [zero]) none
  rw [show zero.set x.val true=Bitmap.mask ({x}:Finset (Fin R)) from TwoDirectSingleton.zero_onehot x] at h
  apply stage setLayout Phase.set .done MaskRankSet.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (MaskRankSet.owners ix zero [] j).map id=_
    rw [List.map_id];rfl
  · funext j
    change (MaskRankSet.owners [] (Bitmap.mask {x}) [] j).map id=_
    rw [List.map_id]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
def price (R tableLength:ℕ):ℕ:=9*R+3*tableLength+19
theorem actual (T:TwoTable R r N) (x:Fin R):
    let ix:=List.replicate x.val false
    let zero:=List.replicate R false
    ∃ n≤price R (table T).length,
      Ticks (TM2.step machine) n (cfg (some (.copy 0 .take)) ix zero [] (table T) [] [] [])
      (cfg none ix zero [] (table T) (ranks T x) [] (Bitmap.mask ({x}:Finset (Fin R)))):=by
  intro ix zero
  have h1:=copy_read ix zero (table T)
  have h2:=copy_index ix zero (table T)
  have h3:=copy_zero ix zero (table T)
  obtain ⟨n,hn,h4⟩:=read_stage T x
  have h5:=set_stage T x
  have h6:Ticks (TM2.step machine) 1 (cfg (some .done) ix zero [] (table T) (ranks T x) [] (Bitmap.mask {x}))
      (cfg none ix zero [] (table T) (ranks T x) [] (Bitmap.mask {x})):=ticks_one rfl
  refine ⟨(2*ix.length+3)+(2*ix.length+3)+(2*zero.length+3)+n+(3*x.val+4)+1,?_,?_⟩
  · have hx:=x.isLt
    simp [price,ix,zero];omega
  · exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
end SharpSparseBases.Algorithm.Binary.TwoFixedRow
