module
public import SharpSparseBases.AlgorithmMachineRowRankExtract
public import SharpSparseBases.AlgorithmMachinePrefixMask
public import SharpSparseBases.AlgorithmMachineCompactCopy

/-! Actual source row values to two membership bitmaps: one for all
requested row outputs, one for the actual selected target. The row
wire is copied physically once; the target value is extracted by a
charged unary record-index scan, not supplied separately. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRowMasks
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | rank (j : RowRankExtract.Bank) | any (j : PrefixMask.Bank)
  | target | work | setSaved deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p : CompactCopy.Phase) | any (p : PrefixMask.Phase)
  | resetRank | rank (p : RowRankExtract.Phase) | target (p : MaskRankSet.Phase) | done deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def copySlot : CompactCopy.Bank→Bank
  | .source=>.rank .row | .work=>.work | .out=>.any .prefixWire
def copyLayout : Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def anyLayout : Layout PrefixMask.Alphabet Alphabet:=⟨⟨Bank.any,fun _ _ h=>Bank.any.inj h⟩,fun _=>Equiv.refl Bool⟩
def rankLayout : Layout RowRankExtract.Alphabet Alphabet:=⟨⟨Bank.rank,fun _ _ h=>Bank.rank.inj h⟩,fun _=>Equiv.refl Bool⟩
def targetSlot : MaskRankSet.Bank→Bank | .index=>.rank .result | .mask=>.target | .saved=>.setSaved
def targetLayout : Layout MaskRankSet.Alphabet Alphabet:=⟨⟨targetSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.any .next) (CompactCopy.machine p)
  | .any p=>relocate anyLayout Phase.any (fun _=>.resetRank) (PrefixMask.machine p)
  | .resetRank=>.load (fun _=>none) (.goto fun _=>.rank .next)
  | .rank p=>relocate rankLayout Phase.rank (fun _=>.target .index) (RowRankExtract.machine p)
  | .target p=>relocate targetLayout Phase.target (fun _=>.done) (MaskRankSet.machine p)
  | .done=>.halt
def owners (rank : RowRankExtract.Bank→List Bool) (any : PrefixMask.Bank→List Bool) (target : List Bool):Bank→List Bool
  | .rank j=>rank j | .any j=>any j | .target=>target | _=>[]
def input (row : List ℕ) (a N : ℕ):Cfg :=
  ⟨some (.copy .take),none,owners (RowRankExtract.input row a).stk
    (PrefixMask.owners [] [] (List.replicate N false) []) (List.replicate N false)⟩
def anyMask (row : List ℕ) (N : ℕ):List Bool:=PrefixMask.writeRanks (List.replicate N false) row
def targetMask (j N : ℕ):List Bool:=(List.replicate N false).set j true
def output (row : List ℕ) (j N : ℕ):Cfg :=
  ⟨none,none,owners (fun _=>[]) (PrefixMask.output (anyMask row N)).stk (targetMask j N)⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤3 := by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | any p=>rw [machine,relocate_calls];exact (PrefixMask.stack_calls p).trans (by decide)
  | rank p=>rw [machine,relocate_calls];exact (RowRankExtract.stack_calls p).trans (by decide)
  | target p=>rw [machine,relocate_calls];exact (MaskRankSet.stack_calls p).trans (by decide)
  | resetRank=>decide
  | done=>decide

theorem encoded_masks (row : List ℕ) (a N : ℕ) (ha : a<row.length) (hrow : ∀ j∈row,j<N) :
    ∃ t ≤ 5*(PrefixRankAppend.wire row).length+((row.map fun j=>4*j+6).sum)+3*row[a]+16,
      Ticks (TM2.step machine) t (input row a N) (output row row[a] N) := by
  let wire:=PrefixRankAppend.wire row
  let rI:=(RowRankExtract.input row a).stk
  let aI:=(PrefixMask.input row N).stk
  let aO:=(PrefixMask.output (anyMask row N)).stk
  let zero:=List.replicate N false
  have h:=CompactCopy.encoded_copy wire [] none
  have hr : Related copyLayout Phase.copy (fun _=>.any .next)
      (CompactCopy.cfg .take none wire [] []) (input row a N) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((input row a N).stk (copySlot j)).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.any .next)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have he : u=owners rI aI zero := by
    funext q
    have hget (j : CompactCopy.Bank) : u (copySlot j)=owners rI aI zero (copySlot j) := by
      have h:=congrFun huv j;change (u (copySlot j)).map id=_ at h;rw [List.map_id] at h
      cases j <;> simpa [copySlot,CompactCopy.owners,owners,rI,aI,RowRankExtract.input,RowRankExtract.cfg,RowRankExtract.owners,wire,PrefixMask.input,PrefixMask.cfg,PrefixMask.owners] using h
    cases q with
    | work=>exact hget .work
    | target | setSaved=>apply huf;intro j;cases j <;> intro h <;> cases h
    | rank j=>cases j <;> first | exact hget .source | (apply huf;intro q;cases q <;> intro h <;> cases h)
    | any j=>cases j with
      | prefixWire=>exact hget .out
      | set j=>apply huf;intro q;cases q <;> intro h <;> cases h
  subst u
  have hp:=PrefixMask.encoded row N hrow
  have hr' : Related anyLayout Phase.any (fun _=>.resetRank)
      (PrefixMask.input row N) ⟨some (.any .next),none,owners rI aI zero⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (aI j).map id=_;simp [aI]
  obtain ⟨v,hv,hvv,hvf⟩:=halt_to_next anyLayout Phase.any (fun _=>.resetRank)
    PrefixMask.machine machine (fun _=>rfl) hp hr'
  have hv' : v=owners rI aO zero := by
    funext q;cases q with
    | any q=>have h:=congrFun hvv q;change (v (.any q)).map id=aO q at h;simpa [owners] using h
    | _=>exact hvf _ (by intro j h;cases h)
  subst v
  have hreset : TM2.step machine ⟨some .resetRank,some false,owners rI aO zero⟩=
      some ⟨some (.rank .next),none,owners rI aO zero⟩:=rfl
  obtain ⟨t,ht,hrank⟩:=RowRankExtract.encoded row a ha
  have hr'' : Related rankLayout Phase.rank (fun _=>.target .index)
      (RowRankExtract.input row a) ⟨some (.rank .next),none,owners rI aO zero⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (rI j).map id=_;simp [rI]
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next rankLayout Phase.rank (fun _=>.target .index)
    RowRankExtract.machine machine (fun _=>rfl) hrank hr''
  let rO:=(RowRankExtract.output row[a]).stk
  have hz' : z=owners rO aO zero := by
    funext q;cases q with
    | rank q=>have h:=congrFun hzv q;change (z (.rank q)).map id=rO q at h;simpa [owners] using h
    | _=>exact hzf _ (by intro j h;cases h)
  subst z
  have hj : row[a]<N:=hrow _ (List.getElem_mem ha)
  have htarget:=MaskRankSet.encoded zero row[a] (by simpa [zero] using hj) none
  have hR : Related targetLayout Phase.target (fun _=>.done)
      (MaskRankSet.cfg (some .index) none (List.replicate row[a] false) zero [])
      ⟨some (.target .index),none,owners rO aO zero⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners rO aO zero (targetSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨q,hq,hqv,hqf⟩:=halt_to_next targetLayout Phase.target (fun _=>.done)
    MaskRankSet.machine machine (fun _=>rfl) htarget hR
  have hget (j : MaskRankSet.Bank) : q (targetSlot j)=(output row row[a] N).stk (targetSlot j) := by
    have h:=congrFun hqv j;change (q (targetSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have hq' : q=(output row row[a] N).stk := by
    funext j;cases j with
    | target=>exact hget .mask
    | setSaved=>exact hget .saved
    | rank j=>cases j <;> first | exact hget .index | (apply hqf;intro q;cases q <;> intro h <;> cases h)
    | _=>apply hqf;intro q;cases q <;> intro h <;> cases h
  rw [hq'] at hq
  have hlast : TM2.step machine ⟨some .done,none,(output row row[a] N).stk⟩=some (output row row[a] N):=rfl
  have hf:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hu hv) (ticks_one hreset)) hz) hq) (ticks_one hlast)
  refine ⟨_,?_,hf⟩
  change _ ≤ 5*wire.length+((row.map fun j=>4*j+6).sum)+3*row[a]+16
  change t≤3*wire.length+5 at ht
  omega

end SharpSparseBases.Algorithm.Binary.TwoRowMasks
