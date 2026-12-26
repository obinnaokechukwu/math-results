module
public import SharpSparseBases.AlgorithmMachineTwoLibraryProgram

/-! Literal finite preparation sequence for every H2 source trial.
Starts from actual unary parameters, computed widths and literal table
words, creates all physical constant/derived library records without
a computed-state reset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibrarySource
open Turing
open ConditionalTM2 (Ticks)
open TwoLibraryOps TwoLibraryProgram
open TwoFrameLibrary (Base)
open TwoCountJobs TwoScoreSource
def z (j:Base):Data:=.inl j
def a (j:Aux):Data:=.inr j
def ops:Fin 32→Op:=
  ![.copy ⟨(z .zeroR,z .radixR),by decide⟩,.pop (base .radixR),
    .copy ⟨(z .zeroC,z .radixC),by decide⟩,.pop (base .radixC),
    .copy ⟨(z .zeroB,a .futureCount),by decide⟩,.pop (aux .futureCount),
    .copy ⟨(a .rawK,a .markedCount),by decide⟩,.pop (aux .markedCount),
    .bits ⟨(z .zeroB,z (.future true)),by decide⟩ .ones,
    .bits ⟨(a .futureCount,z (.future false)),by decide⟩ .ones,
    .bits ⟨(z .zeroW,z .oneW),by decide⟩ .unit,
    .bits ⟨(z .zeroW,z .revOneW),by decide⟩ .unitRev,
    .bits ⟨(z .zeroV,z .revOneV),by decide⟩ .unitRev,
    .push (base .falseOne) false,.push (base .falseTwo) false,.push (base .falseTwo) false,
    .push (base (.cap true false)) false,.push (base (.query true false)) false,.caps true false,
    .push (base (.cap true true)) false,.push (base (.query true true)) false,.caps true true,
    .push (base (.cap false false)) false,.push (base (.query false false)) false,.caps false false,
    .push (base (.cap false true)) false,.push (base (.query false true)) false,.caps false true,
    .push (.work 1) false,.push (.work 2) false,.push (base .denomOne) false,.denom]
def params (N R r B k:ℕ):P:=⟨B,k,width N B,scaleWidth N B R r⟩
def input (N R r B k t:ℕ) (tab I M out:List Bool):Bank→List Bool
  | .data (.inl .zeroN)=>List.replicate N false
  | .data (.inl .zeroR)=>List.replicate R false
  | .data (.inl .zeroC)=>List.replicate r false
  | .data (.inl .zeroB)=>List.replicate B false
  | .data (.inl .zeroT)=>List.replicate t false
  | .data (.inl .zeroW)=>List.replicate (width N B) false
  | .data (.inl .zeroV)=>List.replicate (scaleWidth N B R r) false
  | .data (.inl .pad)=>List.replicate (scaleWidth N B R r-width N B) false
  | .data (.inl .table)=>tab
  | .data (.inl (.dense false))=>I
  | .data (.inl (.dense true))=>M
  | .data (.inl .tail)=>out
  | .data (.inr .rawK)=>List.replicate k false
  | _=>[]
theorem tail_replicate (n:ℕ) (b:Bool):(List.replicate n b).tail=List.replicate (n-1) b:=by cases n <;> rfl
theorem width_pos (N B:ℕ):0<width N B:=by unfold width htwoCoefficientWidth;omega
theorem scale_pos (N B R r:ℕ):0<scaleWidth N B R r:=
  (width_pos N B).trans_le (scaleWidth_le N B R r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem valid (N R r B k t:ℕ) (tab I M out:List Bool)
    (hB:B<2^width N B) (hk:k-1<2^width N B) (i:Fin 32):
    Valid (params N R r B k)
      (state ops (params N R r B k) (input N R r B k t tab I M out) i.val) (ops i):=by
  have hw:=width_pos N B
  have hv:=scale_pos N B R r
  have hB':B-1<2^width N B:=lt_of_le_of_lt (Nat.sub_le ..) hB
  fin_cases i <;>
    simp [Valid,ops,state,applyOp,params,input,source,dest,base,aux,z,a,bitsWord,
      tail_replicate,OnesWire.bits_zero_word,ell,capOutput,denomOutput,future,
      hw,hv,hB,hB',hk,Nat.ne_of_gt hw,Nat.ne_of_gt hv]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem output_exact (N R r B k t:ℕ) (tab I M out:List Bool) (j:Base):
    state ops (params N R r B k) (input N R r B k t tab I M out) 32 (base j)=
      TwoFrameLibrary.value N R r B k t tab I M out j:=by
  have hw:=width_pos N B
  have hv:=scale_pos N B R r
  cases j <;> try (rename_i b;cases b)
  all_goals simp [ops,state,applyOp,params,input,source,dest,base,aux,z,a,bitsWord,
      tail_replicate,OnesWire.bits_zero_word,ell,capOutput,denomOutput,future,
      TwoFrameLibrary.value,TwoFrameLibrary.deg,TwoLibraryOps.bits_unit,TwoLibraryOps.bits_unit_rev,hw,hv]
  all_goals try (rename_i b;cases b <;> simp [TwoFrameLibrary.deg])
  all_goals first | exact TwoLibraryOps.bits_unit_rev _ hv | (cases hw' : width N B <;> simp_all [bits,OnesWire.bits_zero_word,OnesWire.bits_one_word])
theorem actual (N R r B k t:ℕ) (tab I M out:List Bool)
    (hB:B<2^width N B) (hk:k-1<2^width N B):
    ∃ n≤steps ops (params N R r B k) (input N R r B k t tab I M out) 32+1,∃ s,
      Ticks (TM2.step (TwoLibraryProgram.machine ops)) n
        (TwoLibraryProgram.cfg (some (entry ops 0)) (input N R r B k t tab I M out))
        (TwoLibraryProgram.cfg none s) ∧
      ∀ j:Base,s (base j)=TwoFrameLibrary.value N R r B k t tab I M out j:=by
  obtain ⟨n,hn,h⟩:=encoded ops (params N R r B k) (input N R r B k t tab I M out) (by decide)
    (valid N R r B k t tab I M out hB hk)
  exact ⟨n,hn,_,h,output_exact N R r B k t tab I M out⟩
end SharpSparseBases.Algorithm.Binary.TwoLibrarySource
