module
public import SharpSparseBases.AlgorithmMachineGridRowTrimJoin
public import SharpSparseBases.AlgorithmMachineGridMaskMarks
public import SharpSparseBases.AlgorithmMachineGridFoldOr

/-! Actual row projection controller: raw tuple-major class-membership
bits undergo first-site retention and trimming; actual original mark
vectors are gated by this physically selected mask; two OR reductions
produce coverage I and y-major marked words. No trimmed mask or gated
mark stream is an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedRow
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | trim (k:GridRowTrimJoin.Bank) | gate (k:GridMaskMarks.Bank) | foldI (k:GridFoldOr.Bank) | foldM (k:GridFoldOr.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | trim (p:GridRowTrimJoin.Phase) | gate (p:GridMaskMarks.Phase) | foldI (p:GridFoldOr.Phase) | foldM (p:GridFoldOr.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def trimLayout : Layout GridRowTrimJoin.Alphabet Alphabet:=⟨⟨Bank.trim,fun _ _ h=>Bank.trim.inj h⟩,fun _=>Equiv.refl Bool⟩
def gateSlot : GridMaskMarks.Bank→Bank | .select=>.trim (.inr .out) | k=>.gate k
def gateLayout : Layout GridMaskMarks.Alphabet Alphabet:=⟨⟨gateSlot,by intro k l h;cases k <;> cases l <;> simp_all [gateSlot]⟩,fun _=>Equiv.refl Bool⟩
def foldISlot : GridFoldOr.Bank→Bank | .input=>.trim (.inr .out) | .front=>.trim (.inl .front) | k=>.foldI k
def foldMSlot : GridFoldOr.Bank→Bank | .input=>.gate .out | k=>.foldM k
def foldILayout : Layout GridFoldOr.Alphabet Alphabet:=⟨⟨foldISlot,by intro k l h;cases k <;> cases l <;> simp_all [foldISlot]⟩,fun _=>Equiv.refl Bool⟩
def foldMLayout : Layout GridFoldOr.Alphabet Alphabet:=⟨⟨foldMSlot,by intro k l h;cases k <;> cases l <;> simp_all [foldMSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .trim p=>relocate trimLayout Phase.trim (fun _=>.gate .site) (GridRowTrimJoin.machine p)
 | .gate p=>relocate gateLayout Phase.gate (fun _=>.foldI .scan) (GridMaskMarks.machine p)
 | .foldI p=>relocate foldILayout Phase.foldI (fun _=>.foldM .scan) (GridFoldOr.machine p)
 | .foldM p=>relocate foldMLayout Phase.foldM (fun _=>.done) (GridFoldOr.machine p)
 | .done=>.halt

def owners (trim : GridRowTrimJoin.Bank→List Bool) (gate : GridMaskMarks.Bank→List Bool)
    (foldI foldM : GridFoldOr.Bank→List Bool):Bank→List Bool
 | .trim k=>trim k | .gate .select=>[] | .gate k=>gate k | .foldI .input | .foldI .front | .foldM .input=>[]
 | .foldI k=>foldI k | .foldM k=>foldM k

def rawMarkWire (blocks:List (List (Bool×List Bool))):List Bool:=blocks.flatMap fun xs=>xs.flatMap Prod.snd

def input (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool))):Cfg:=
  ⟨some (.trim (.retain .scan)),none,owners (GridRowTrimJoin.owners raw.flatten (GridRetainMask.tokens N) [] (GridTrimMask.tokens T) [])
    (GridMaskMarks.owners [] (rawMarkWire blocks) (GridMaskMarks.tokens C) [] [] [] [] [])
    (GridFoldOr.owners [] [] [] [] [] [] []) (GridFoldOr.owners [] (GridFoldOr.tokens (N*C)) [] [] [] [] [])⟩

def iBlocks (blocks:List (List (Bool×List Bool))):List (List Bool):=blocks.map (List.map Prod.fst)
def mBlocks (blocks:List (List (Bool×List Bool))):List (List Bool):=blocks.map GridMaskMarks.masked

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | trim p=>rw [machine,relocate_calls];exact GridRowTrimJoin.stack_calls p
  | gate p=>rw [machine,relocate_calls];exact GridMaskMarks.stack_calls p
  | foldI p | foldM p=>rw [machine,relocate_calls];exact (GridFoldOr.stack_calls p).trans (by decide)
  | done=>decide

theorem flatten_i (bs:List (List (Bool×List Bool))): (iBlocks bs).flatten=bs.flatten.map Prod.fst:=by
  induction bs with | nil=>rfl | cons x xs ih=>simp [iBlocks,List.flatten_cons,List.map_append]
theorem flatten_m (bs:List (List (Bool×List Bool))): (mBlocks bs).flatten=GridMaskMarks.masked bs.flatten:=by
  induction bs with
  | nil=>rfl
  | cons x xs ih=>
    change GridMaskMarks.masked x++(mBlocks xs).flatten=GridMaskMarks.masked (x++xs.flatten)
    rw [ih]
    exact List.flatMap_append.symm
theorem flatten_raw (bs:List (List (Bool×List Bool))):rawMarkWire bs=bs.flatten.flatMap Prod.snd:=by
  induction bs with
  | nil=>rfl
  | cons x xs ih=>
    change x.flatMap Prod.snd++rawMarkWire xs=(x++xs.flatten).flatMap Prod.snd
    rw [ih,List.flatMap_append]

theorem masked_length (C:ℕ) (xs:List (Bool×List Bool)) (h:∀z∈xs,z.2.length=C):
    (GridMaskMarks.masked xs).length=xs.length*C := by
  induction xs with
  | nil=>simp [GridMaskMarks.masked]
  | cons z zs ih=>
    change ((z.2.map (fun v=>z.1&&v))++GridMaskMarks.masked zs).length=(zs.length+1)*C
    rw [List.length_append,List.length_map,h z (by simp),ih (fun t ht=>h t (by simp [ht])),Nat.add_mul,Nat.one_mul]
    omega

def price (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool))):ℕ:=
  (7*raw.flatten.length+(raw.length-1)*(N+2)+2*N+T+13)+
  (blocks.flatten.length*(2*C+4)+(rawMarkWire blocks).length+(mBlocks blocks).flatten.length+5)+
  (4*(iBlocks blocks).flatten.length+((iBlocks blocks).length-1)*(N+2)+N+5)+
  (4*(mBlocks blocks).flatten.length+((mBlocks blocks).length-1)*(N*C+2)+N*C+5)+1

set_option linter.unusedSimpArgs false in
theorem encoded (N C T:ℕ) (hN:0<N) (hC:0<C) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool)))
    (hraw:∀r∈raw,r.length=N) (hne:raw≠[]) (hblocks:∀xs∈blocks,xs.length=N) (hbne:blocks≠[])
    (hmarks:∀xs∈blocks,∀z∈xs,z.2.length=C)
    (he:(iBlocks blocks).flatten=GridTrimMask.mask T (GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw)):
    ∃ n≤price N C T raw blocks,∃ out:Cfg,Ticks (TM2.step machine) n (input N C T raw blocks) out ∧ out.l=none ∧ out.var=none ∧
      out.stk (.foldI .out)=GridFoldOr.finalSeen (GridFoldOr.tokens N) (iBlocks blocks) ∧
      out.stk (.foldM .out)=GridFoldOr.finalSeen (GridFoldOr.tokens (N*C)) (mBlocks blocks) := by
  let X:=input N C T raw blocks
  let retained:=GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw
  let trimmed:=GridTrimMask.mask T retained
  let rows:=blocks.flatten
  let gated:=GridMaskMarks.masked rows
  obtain ⟨nt,hnt,ht⟩:=GridRowTrimJoin.encoded_row_trim N T hN raw hraw hne
  have hrel:Related trimLayout Phase.trim (fun _=>.gate .site)
      (GridRowTrimJoin.cfg (some (.retain .scan)) none raw.flatten (GridRetainMask.tokens N) [] (GridTrimMask.tokens T) []) X:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (GridRowTrimJoin.owners raw.flatten (GridRetainMask.tokens N) [] (GridTrimMask.tokens T) [] k).map id=_;rw [List.map_id];rfl
  obtain ⟨s0,hs0,hv0,hf0⟩:=halt_to_next trimLayout Phase.trim (fun _=>.gate .site) GridRowTrimJoin.machine machine (fun _=>rfl) ht hrel
  have g0 (k:GridRowTrimJoin.Bank):s0 (.trim k)=GridRowTrimJoin.owners raw.flatten (GridRetainMask.tokens N) retained (GridTrimMask.tokens T) trimmed k:=by
    have h:=congrFun hv0 k;change (s0 (.trim k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hmark:∀z∈rows,z.2.length=C:=by
    intro z hz;obtain ⟨xs,hxs,hz'⟩:=List.mem_flatten.mp hz;exact hmarks xs hxs z hz'
  obtain ⟨ng,hng,hg⟩:=GridMaskMarks.encoded C rows hmark
  have hsel:rows.map Prod.fst=trimmed:=(flatten_i blocks).symm.trans he
  have hwire:rows.flatMap Prod.snd=rawMarkWire blocks:=(flatten_raw blocks).symm
  have hrG:Related gateLayout Phase.gate (fun _=>.foldI .scan)
      (GridMaskMarks.cfg .site none (rows.map Prod.fst) (rows.flatMap Prod.snd) (GridMaskMarks.tokens C) [] [] [] [] []) ⟨some (.gate .site),none,s0⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s0 (gateSlot k)).map id=_;rw [List.map_id]
    cases k with
    | select=>simpa [gateSlot,GridRowTrimJoin.owners,GridMaskMarks.cfg,GridMaskMarks.owners,hsel] using g0 (.inr .out)
    | marks | count | used | selectSaved | marksSaved | rev | out=>
      rw [hf0 _ (by intro j;cases j <;> simp [trimLayout,gateSlot])]
      simp [X,input,owners,GridMaskMarks.cfg,GridMaskMarks.owners,gateSlot,hwire]
  obtain ⟨s1,hs1,hv1,hf1⟩:=halt_to_next gateLayout Phase.gate (fun _=>.foldI .scan) GridMaskMarks.machine machine (fun _=>rfl) hg hrG
  change ∀ j,(∀ k,j≠gateLayout.slot k)→s1 j=s0 j at hf1
  have g1 (k:GridMaskMarks.Bank):s1 (gateSlot k)=GridMaskMarks.owners (rows.map Prod.fst) (rows.flatMap Prod.snd) (GridMaskMarks.tokens C) [] [] [] [] gated k:=by
    have h:=congrFun hv1 k;change (s1 (gateSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hi:∀ r∈iBlocks blocks,r.length=N:=by intro r hr;obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hr;simpa using hblocks xs hxs
  have hine:iBlocks blocks≠[]:=by simp [iBlocks,hbne]
  obtain ⟨ni,hni,hI⟩:=GridFoldOr.encoded_or N hN (iBlocks blocks) hi hine
  have hrI:Related foldILayout Phase.foldI (fun _=>.foldM .scan)
      (GridFoldOr.cfg (some .scan) none (iBlocks blocks).flatten (GridFoldOr.tokens N) [] [] [] [] []) ⟨some (.foldI .scan),none,s1⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s1 (foldISlot k)).map id=_;rw [List.map_id]
    cases k with
    | input=>
      change s1 (gateSlot .select)=(iBlocks blocks).flatten
      rw [flatten_i]
      exact g1 .select
    | front=>rw [show s1 (foldISlot .front)=s0 (foldISlot .front) from hf1 _ (by intro k;cases k <;> simp [gateLayout,gateSlot,foldISlot])];exact g0 (.inl .front)
    | back | saved | revMask | reset | out=>
      rw [hf1 _ (by intro k;cases k <;> simp [gateLayout,gateSlot,foldISlot]),hf0 _ (by intro k;cases k <;> simp [trimLayout,foldISlot])];rfl
  obtain ⟨s2,hs2,hv2,hf2⟩:=halt_to_next foldILayout Phase.foldI (fun _=>.foldM .scan) GridFoldOr.machine machine (fun _=>rfl) hI hrI
  change ∀ j,(∀ k,j≠foldILayout.slot k)→s2 j=s1 j at hf2
  have hmrows:∀r∈mBlocks blocks,r.length=N*C:=by
    intro r hr;obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hr;rw [masked_length C xs (hmarks xs hxs),hblocks xs hxs]
  have hmne:mBlocks blocks≠[]:=by simp [mBlocks,hbne]
  obtain ⟨nm,hnm,hM⟩:=GridFoldOr.encoded_or (N*C) (Nat.mul_pos hN hC) (mBlocks blocks) hmrows hmne
  have hrM:Related foldMLayout Phase.foldM (fun _=>.done)
    (GridFoldOr.cfg (some .scan) none (mBlocks blocks).flatten (GridFoldOr.tokens (N*C)) [] [] [] [] []) ⟨some (.foldM .scan),none,s2⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s2 (foldMSlot k)).map id=_;rw [List.map_id]
    cases k with
    | input=>rw [hf2 _ (by intro z;cases z <;> simp [foldILayout,foldISlot,foldMSlot])];simpa [foldMSlot,gateSlot,GridMaskMarks.owners,GridFoldOr.cfg,GridFoldOr.owners,gated,rows,flatten_m] using g1 .out
    | front | back | saved | revMask | reset | out=>
      rw [hf2 _ (by intro z;cases z <;> simp [foldILayout,foldISlot,foldMSlot]),hf1 _ (by intro z;cases z <;> simp [gateLayout,gateSlot,foldMSlot]),hf0 _ (by intro z;cases z <;> simp [trimLayout,foldMSlot])];rfl
  obtain ⟨s3,hs3,hv3,hf3⟩:=halt_to_next foldMLayout Phase.foldM (fun _=>.done) GridFoldOr.machine machine (fun _=>rfl) hM hrM
  change ∀ j,(∀ k,j≠foldMLayout.slot k)→s3 j=s2 j at hf3
  let out:Cfg:=⟨none,none,s3⟩
  have he' : TM2.step machine ⟨some .done,none,s3⟩=some out:=rfl
  refine ⟨nt+ng+ni+nm+1,?_,out,ticks_join (ticks_join (ticks_join (ticks_join hs0 hs1) hs2) hs3) (ticks_one he'),rfl,rfl,?_,?_⟩
  · unfold price
    change ng≤blocks.flatten.length*(2*C+4)+(rows.flatMap Prod.snd).length+(GridMaskMarks.masked rows).length+5 at hng
    rw [hwire,←flatten_m] at hng
    omega
  · change s3 (.foldI .out)=_
    rw [hf3 _ (by intro z;cases z <;> simp [foldMLayout,foldMSlot])]
    have h:=congrFun hv2 GridFoldOr.Bank.out;change (s2 (.foldI .out)).map id=_ at h;rw [List.map_id] at h;exact h
  · have h:=congrFun hv3 GridFoldOr.Bank.out;change (s3 (.foldM .out)).map id=_ at h;rw [List.map_id] at h;exact h
end SharpSparseBases.Algorithm.Binary.GridProjectedRow
