module
public import SharpSparseBases.AlgorithmMachineTwoFixedRowSource
public import SharpSparseBases.AlgorithmTwoDirectOuter

/-! Actual singleton and immediate-finish components from the fixed
row's physically decoded rank stream. A paid copy feeds the real
PrefixMask union; another physical zero copy provides its mutable mask.
Original rank stream then drives each actual singleton record. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFixedRowTrials
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open TwoSampleRowSource
inductive Bank | single (j:TwoDirectSingleton.Bank) | finish (j:PrefixMask.Bank) | copyWork deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (isRank:Bool) (p:CompactCopy.Phase) | finish (p:PrefixMask.Phase)
  | clear | single (p:TwoDirectSingleton.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot (isRank:Bool):CompactCopy.Bank→Bank
  | .source=>.single (if isRank then .stream else .zero)
  | .work=>.copyWork
  | .out=>.finish (if isRank then .prefixWire else .set .mask)
def copyLayout (isRank:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot isRank,by cases isRank <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def finishLayout:Layout PrefixMask.Alphabet Alphabet:=
  ⟨⟨Bank.finish,fun _ _ h=>Bank.finish.inj h⟩,fun _=>Equiv.refl Bool⟩
def singleLayout:Layout TwoDirectSingleton.Alphabet Alphabet:=
  ⟨⟨Bank.single,fun _ _ h=>Bank.single.inj h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (isRank:Bool):Phase:=if isRank then .copy false .take else .finish .next
def machine:Phase→Stmt
  | .copy isRank p=>relocate (copyLayout isRank) (Phase.copy isRank) (fun _=>afterCopy isRank) (CompactCopy.machine p)
  | .finish p=>relocate finishLayout Phase.finish (fun _=>.clear) (PrefixMask.machine p)
  | .clear=>.load (fun _=>none) (.goto fun _=>.single .head)
  | .single p=>relocate singleLayout Phase.single (fun _=>.done) (TwoDirectSingleton.machine p)
  | .done=>.halt
def owners (stream zero row out finishWire finishMask:List Bool):Bank→List Bool
  | .single j=>TwoDirectSingleton.owners stream zero [] row [] out j
  | .finish j=>PrefixMask.owners finishWire [] finishMask [] j
  | .copyWork=>[]
def cfg (q:Option Phase) (r:Register) (stream zero row out finishWire finishMask:List Bool):Cfg:=
  ⟨q,r,owners stream zero row out finishWire finishMask⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy sel p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | finish p=>rw [machine,relocate_calls];exact (PrefixMask.stack_calls p).trans (by decide)
  | single p=>rw [machine,relocate_calls];exact TwoDirectSingleton.calls p
  | _=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {r:Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,r,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false
theorem copy_rank (stream zero row out:List Bool):
    Ticks (TM2.step machine) (2*stream.length+3)
      (cfg (some (.copy true .take)) none stream zero row out [] [])
      (cfg (some (.copy false .take)) none stream zero row out stream []):=by
  have h:=CompactCopy.encoded_copy stream [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout true) (Phase.copy true) (.copy false .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,TwoDirectSingleton.owners,PrefixMask.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,TwoDirectSingleton.owners,PrefixMask.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | finish j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem copy_zero (stream zero row out:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy false .take)) none stream zero row out stream [])
      (cfg (some (.finish .next)) none stream zero row out stream zero):=by
  have h:=CompactCopy.encoded_copy zero [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout false) (Phase.copy false) (.finish .next) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,TwoDirectSingleton.owners,PrefixMask.owners,MaskRankSet.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,TwoDirectSingleton.owners,PrefixMask.owners,MaskRankSet.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | finish j=>cases j with
      | set j=>cases j <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
    | _=>rfl
variable {N R r:ℕ}
def rowRanks (T:TwoTable R r N) (x:Fin R):List (Fin N):=List.ofFn fun a:Fin r=>T.F x a emptyMiddle
theorem rowRanks_wire (T:TwoTable R r N) (x:Fin R):
    PrefixRankAppend.wire ((rowRanks T x).map Fin.val)=TwoFixedRow.ranks T x:=by
  rw [rowRanks,List.map_ofFn];rfl
theorem finish_stage (T:TwoTable R r N) (x:Fin R):
    let stream:=TwoFixedRow.ranks T x
    let zero:=List.replicate N false
    let row:=Bitmap.mask ({x}:Finset (Fin R))
    let ys:=rowRanks T x
    Ticks (TM2.step machine) (((ys.map Fin.val).map (fun j=>4*j+6)).sum+2)
      (cfg (some (.finish .next)) none stream zero row [false] stream zero)
      (cfg (some .clear) (some false) stream zero row [false] [] (Bitmap.mask (ys.toFinset))) :=by
  intro stream zero row ys
  have h:=PrefixMask.encoded_source ys
  apply stage finishLayout Phase.finish .clear PrefixMask.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (PrefixMask.owners stream [] zero [] j).map id=_
    rw [List.map_id]
    unfold PrefixMask.input PrefixMask.cfg
    rw [show PrefixRankAppend.wire (ys.map Fin.val)=stream from rowRanks_wire T x]
  · funext j
    change (PrefixMask.owners [] [] (Bitmap.mask ys.toFinset) [] j).map id=_
    rw [List.map_id]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
theorem single_stage (T:TwoTable R r N) (x:Fin R) (fmask:List Bool):
    ∃ n≤r*(7*N+5*(R+N)+23)+2,
      Ticks (TM2.step machine) n
        (cfg (some (.single .head)) none (TwoFixedRow.ranks T x) (List.replicate N false)
          (Bitmap.mask ({x}:Finset (Fin R))) [false] [] fmask)
        (cfg (some .done) (some false) [] (List.replicate N false) (Bitmap.mask ({x}:Finset (Fin R)))
          (TrialList.queueWire ((directSingleTrials T x).reverse.map (fun tr=>Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last))) [] fmask):=by
  obtain ⟨n,hn,h⟩:=TwoDirectSingleton.encoded_source T x
  refine ⟨n,hn,?_⟩
  apply stage singleLayout Phase.single .done TwoDirectSingleton.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (TwoDirectSingleton.owners (TwoFixedRow.ranks T x) (List.replicate N false) [] (Bitmap.mask {x}) [] [false] j).map id=_
    rw [List.map_id];rfl
  · funext j
    change (TwoDirectSingleton.owners [] (List.replicate N false) [] (Bitmap.mask {x}) [] _ j).map id=_
    rw [List.map_id]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
def singletonQueue (T:TwoTable R r N) (x:Fin R):List Bool:=
  TrialList.queueWire ((directSingleTrials T x).reverse.map (fun tr=>Bitmap.mask tr.box.rows++Bitmap.mask tr.box.last))
theorem finish_mask (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)):
    (rowRanks (relabelTwo T S) x).toFinset=(directFinish T x S).last:=by
  ext y
  simp only [rowRanks,List.mem_toFinset,List.mem_ofFn,directFinish,twoBox,Finset.mem_image,relabelTwo]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨S.orderEmbOfFin rfl i,S.orderEmbOfFin_mem rfl i,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    have h:a∈Finset.image (S.orderEmbOfFin rfl) Finset.univ:=by simpa using ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact ⟨i,rfl⟩
theorem finish_time (T:TwoTable R r N) (x:Fin R):
    (((rowRanks T x).map Fin.val).map (fun j=>4*j+6)).sum≤r*(4*N+6):=by
  have h:∀ j∈((rowRanks T x).map Fin.val).map (fun j=>4*j+6),j≤4*N+6:=by
    intro j hj
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hj
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hq
    have h:=a.isLt
    omega
  have hh:=List.sum_le_length_nsmul _ _ h
  simpa [rowRanks,nsmul_eq_mul] using hh
def price (N R r streamLen:ℕ):ℕ:=2*streamLen+3+2*N+3+(r*(4*N+6)+2)+1+(r*(7*N+5*(R+N)+23)+2)+1
theorem actual (T:TwoTable R r N) (x:Fin R):
    let stream:=TwoFixedRow.ranks T x
    let zero:=List.replicate N false
    let row:=Bitmap.mask ({x}:Finset (Fin R))
    ∃ n≤price N R r stream.length,
      Ticks (TM2.step machine) n (cfg (some (.copy true .take)) none stream zero row [false] [] [])
      (cfg none (some false) [] zero row (singletonQueue T x) [] (Bitmap.mask (rowRanks T x).toFinset)):=by
  intro stream zero row
  have h1:=copy_rank stream zero row [false]
  have h2:=copy_zero stream zero row [false]
  have h3:=finish_stage T x
  have h4:Ticks (TM2.step machine) 1
      (cfg (some .clear) (some false) stream zero row [false] [] (Bitmap.mask (rowRanks T x).toFinset))
      (cfg (some (.single .head)) none stream zero row [false] [] (Bitmap.mask (rowRanks T x).toFinset)):=ticks_one rfl
  obtain ⟨n,hn,h5⟩:=single_stage T x (Bitmap.mask (rowRanks T x).toFinset)
  have h6:Ticks (TM2.step machine) 1
      (cfg (some .done) (some false) [] zero row (singletonQueue T x) [] (Bitmap.mask (rowRanks T x).toFinset))
      (cfg none (some false) [] zero row (singletonQueue T x) [] (Bitmap.mask (rowRanks T x).toFinset)):=ticks_one rfl
  refine ⟨(2*stream.length+3)+(2*zero.length+3)+(((rowRanks T x).map Fin.val).map (fun j=>4*j+6)).sum+2+1+n+1,?_,?_⟩
  · have h:=finish_time T x
    simp only [List.map_map] at h
    simp [price,zero];omega
  · have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
    exact h
end SharpSparseBases.Algorithm.Binary.TwoFixedRowTrials
