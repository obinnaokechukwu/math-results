module
public import SharpSparseBases.AlgorithmMachineTwoResidualPrepare
public import SharpSparseBases.AlgorithmMachineClassRawTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace TwoResidualBlock
namespace Phase
deriving instance Fintype for TwoResidualBlock.Phase
end Phase
end TwoResidualBlock
namespace TwoResidualRow
namespace Phase
deriving instance Fintype for TwoResidualRow.Phase
end Phase
end TwoResidualRow
namespace TwoResidualMatrix
namespace Phase
deriving instance Fintype for TwoResidualMatrix.Phase
end Phase
end TwoResidualMatrix
namespace TwoResidualPrepare
namespace Phase
deriving instance Fintype for TwoResidualPrepare.Phase
end Phase
instance :Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support :∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+5*(2*(L+5*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 5 hL stack_calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (N C:ℕ):ℕ:=N+C+N*C*N
set_option linter.unusedSimpArgs false in
theorem input_bound (N C:ℕ) (orig mask:List Bool) (hO:orig.length=N*C*N) (hM:mask.length=C):
    Bounded (input N orig mask).stk (inputP N C):=by
  intro k
  cases k with
  | matrix j=>cases j with
    | child j=>cases j with
      | child j=>cases j <;> simp [input,cfg,owners,TwoResidualMatrix.owners,TwoResidualRow.owners,TwoResidualBlock.owners,inputP]
      | _=>simp [input,cfg,owners,TwoResidualMatrix.owners,TwoResidualRow.owners,inputP]
    | maskOrig=>simp [input,cfg,owners,TwoResidualMatrix.owners,inputP,hM];omega
    | _=>simp [input,cfg,owners,TwoResidualMatrix.owners,inputP,hM]
  | count j=>cases j <;> simp [input,cfg,owners,inputP]
  | dim=>simp [input,cfg,owners,inputP];omega
  | _=>simp [input,cfg,owners,inputP,hO]
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem encoded_source_one_tape {N C:ℕ} (T:TwoTable N C N) (S:Finset (Fin C)):
    let orig:=DenseRowRead.markedDense (available T) (marks T)
    let mask:=Bitmap.mask S
    let M:=DenseRowRead.markedDense (available (relabelTwo T S)) (marks (relabelTwo T S))
    let I:=DenseRowRead.dense (available (relabelTwo T S))
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (inputP N C) (price N C),
      TrCfg (output N S.card orig mask M I) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP N C) (input N orig mask)) z:=by
  intro orig mask M I
  obtain ⟨n,hn,h⟩:=encoded_source T S
  exact ordinary_run _ _ n _ _ h hn (input_bound N C orig mask
    (by simp [orig,DenseRowRead.markedDense,DenseRowRead.dense,DenseRowRead.rowBits,List.map_ofFn,Function.comp_def])
    (Bitmap.mask_length S))
end TwoResidualPrepare
namespace TwoDirectSingleton
namespace Phase
deriving instance Fintype for TwoDirectSingleton.Phase
end Phase
instance :Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support :∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+3*(2*(L+3*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 3 hL calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (R r N:ℕ):ℕ:=R+N+r*(N+2)+1
set_option linter.unusedSimpArgs false in
theorem wire_bound (xs:List ℕ) (N:ℕ) (h:∀j∈xs,j<N):
    (PrefixRankAppend.wire xs).length≤xs.length*(N+2)+1:=by
  induction xs with
  | nil=>simp [PrefixRankAppend.wire]
  | cons j xs ih=>
    have hj:=h j (by simp)
    have hh:=ih (fun x hx=>h x (by simp [hx]))
    simp [PrefixRankAppend.wire,Recount.addrWire,List.length_flatMap,List.map_ofFn,Nat.add_mul] at hh ⊢
    omega
set_option linter.unusedSimpArgs false in
theorem input_bound (R r N:ℕ) (xs:List ℕ) (row:List Bool) (hx:xs.length=r) (hr:row.length=R) (h:∀j∈xs,j<N):
    Bounded (cfg (some .head) none (PrefixRankAppend.wire xs) (List.replicate N false) [] row [] [false]).stk (inputP R r N):=by
  have hw:=wire_bound xs N h
  rw [hx] at hw
  intro k
  cases k with
  | emit j=>cases j <;> simp [cfg,owners,TwoTrialEmit.owners,inputP,hr];omega
  | stream=>simp [cfg,owners,inputP,hr];omega
  | zero=>simp [cfg,owners,inputP,hr];omega
  | _=>simp [cfg,owners,inputP,hr]
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem encoded_source_one_tape {N R r:ℕ} (T:TwoTable R r N) (x:Fin R):
    let xs:=List.ofFn fun a:Fin r=>(T.F x a emptyMiddle).val
    let row:=Bitmap.mask ({x}:Finset (Fin R))
    let zero:=List.replicate N false
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock (inputP R r N) (r*(7*N+5*(R+N)+23)+2),
      TrCfg (cfg none (some false) [] zero [] row [] (TrialList.queueWire ((directSingleTrials T x).reverse.map
          (fun tr=>Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last)))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP R r N) (cfg (some .head) none (PrefixRankAppend.wire xs) zero [] row [] [false])) z:=by
  intro xs row zero
  obtain ⟨n,hn,h⟩:=encoded_source T x
  have hx:∀j∈xs,j<N:=by intro j hj;obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hj;exact (T.F x a emptyMiddle).isLt
  exact ordinary_run _ _ n _ _ h hn (input_bound R r N xs row (by simp [xs]) (Bitmap.mask_length _) hx)
end TwoDirectSingleton
end
end SharpSparseBases.Algorithm.Binary
