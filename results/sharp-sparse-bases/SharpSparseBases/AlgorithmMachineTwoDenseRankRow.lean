module
public import SharpSparseBases.AlgorithmMachineTwoSingletonMaskRank
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend

/-! Actual repeated singleton block parser for one dense H2 row.
The original unary block width is physically copied for each target.
A literal countdown consumes exactly the requested target blocks;
the reverse rank row is emitted with its real terminal delimiter. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDenseRankRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSingletonMaskRank
inductive Bank | rank (j:TwoSingletonMaskRank.Bank) | widthSeed | count | work deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | copy (p:CompactCopy.Phase) | read (p:TwoSingletonMaskRank.Phase) | terminal | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot:CompactCopy.Bank→Bank | .source=>.widthSeed | .work=>.work | .out=>.rank .width
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readLayout:Layout TwoSingletonMaskRank.Alphabet Alphabet:=⟨⟨Bank.rank,fun _ _ h=>Bank.rank.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .count (fun _ x=>x) (.branch Option.isSome (.load (fun _=>none) (go (.copy .take))) (go .terminal))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.read .start) (CompactCopy.machine p)
  | .read p=>relocate readLayout Phase.read (fun _=>.next) (TwoSingletonMaskRank.machine p)
  | .terminal=>.push (.rank .out) (fun _=>false) (go .done)
  | .done=>.halt
def owners (src width out seed count:List Bool):Bank→List Bool
  | .rank j=>TwoSingletonMaskRank.owners src width out j | .widthSeed=>seed | .count=>count | .work=>[]
def cfg (p:Phase) (src width out seed count:List Bool):Cfg:=⟨some p,none,owners src width out seed count⟩
def denseRow (N:ℕ) (row:List ℕ):List Bool:=row.flatMap (fun j=>oneHot j N)
def input (N:ℕ) (row:List ℕ) (tail:List Bool):Cfg:=
  cfg .next (denseRow N row++tail) [] [] (List.replicate N false) (List.replicate row.length false)
def output (N:ℕ) (row:List ℕ) (tail:List Bool):Cfg:=
  ⟨none,none,owners tail [] (PrefixRankAppend.wire row).reverse (List.replicate N false) []⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | read p=>rw [machine,relocate_calls];exact TwoSingletonMaskRank.stack_calls p
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem next_succ (src out:List Bool) (N c:ℕ):
    TM2.step machine (cfg .next src [] out (List.replicate N false) (List.replicate (c+1) false))=
      some (cfg (.copy .take) src [] out (List.replicate N false) (List.replicate c false)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,List.replicate_succ,Function.update]
  funext j;cases j <;> rfl
theorem copy_run (src out:List Bool) (N c:ℕ):
    Ticks (TM2.step machine) (2*N+3)
      (cfg (.copy .take) src [] out (List.replicate N false) (List.replicate c false))
      (cfg (.read .start) src (List.replicate N false) out (List.replicate N false) (List.replicate c false)):=by
  let seed:=List.replicate N false
  have h:=CompactCopy.encoded_copy seed [] none
  simp only [List.append_nil] at h
  have hr:Related copyLayout Phase.copy (fun _=>.read .start) (CompactCopy.cfg .take none seed [] [])
    (cfg (.copy .take) src [] out seed (List.replicate c false)):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.read .start)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have hg (j:CompactCopy.Bank):u (copySlot j)=CompactCopy.owners seed [] seed j:=by
    have e:=congrFun hp j;change (u (copySlot j)).map id=_ at e;rw [List.map_id] at e;exact e
  have he:u=owners src seed out seed (List.replicate c false):=by
    funext j;cases j with
    | widthSeed=>exact hg .source
    | work=>exact hg .work
    | rank j=>cases j with
      | width=>exact hg .out
      | _=>exact hf _ (by intro k e;cases k <;> cases e)
    | count=>exact hf _ (by intro k e;cases k <;> cases e)
  subst u
  simpa [seed,cfg] using hu
theorem read_run (j N c:ℕ) (tail out:List Bool) (h:j<N):
    Ticks (TM2.step machine) (N+3)
      (cfg (.read .start) (oneHot j N++tail) (List.replicate N false) out (List.replicate N false) (List.replicate c false))
      (cfg .next tail [] (Recount.addrWire j++out) (List.replicate N false) (List.replicate c false)):=by
  have hz:=TwoSingletonMaskRank.encoded j N h tail out
  have hr:Related readLayout Phase.read (fun _=>.next) (TwoSingletonMaskRank.input j N tail out)
    (cfg (.read .start) (oneHot j N++tail) (List.replicate N false) out (List.replicate N false) (List.replicate c false)):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next readLayout Phase.read (fun _=>.next) TwoSingletonMaskRank.machine machine (fun _=>rfl) hz hr
  have he:u=owners tail [] (Recount.addrWire j++out) (List.replicate N false) (List.replicate c false):=by
    funext q;cases q with
    | rank q=>have e:=congrFun hp q;change (u (.rank q)).map id=_ at e;rw [List.map_id] at e;exact e
    | _=>exact hf _ (by intro k e;cases e)
  subst u;exact hu
theorem addr_reverse (j:ℕ):(Recount.addrWire j).reverse=Recount.addrWire j:=by
  simp [Recount.addrWire,List.reverse_cons,List.reverse_append,List.reverse_replicate]
theorem append_run (N:ℕ) (row:List ℕ) (tail out:List Bool) (h:∀ j∈row,j<N):
    Ticks (TM2.step machine) (row.length*(3*N+7))
      (cfg .next (denseRow N row++tail) [] out (List.replicate N false) (List.replicate row.length false))
      (cfg .next tail [] ((row.flatMap Recount.addrWire).reverse++out) (List.replicate N false) []):=by
  induction row generalizing out with
  | nil=>simp [denseRow];exact .nil _
  | cons j row ih=>
    have hj:=h j (by simp)
    have h1:=ticks_one (next_succ (oneHot j N++denseRow N row++tail) out N row.length)
    have h2:=copy_run (oneHot j N++denseRow N row++tail) out N row.length
    have h3:=read_run j N row.length (denseRow N row++tail) out hj
    have h4:=ih (Recount.addrWire j++out) (fun x hx=>h x (by simp [hx]))
    have he:=ticks_join (ticks_join (ticks_join h1 h2) (by simpa only [List.append_assoc] using h3)) h4
    convert he using 1
    · simp [Nat.add_mul];omega
    · simp [denseRow,List.append_assoc]
    · simp [List.reverse_append,addr_reverse,List.append_assoc]
theorem encoded (N:ℕ) (row:List ℕ) (tail:List Bool) (h:∀ j∈row,j<N):
    Ticks (TM2.step machine) (row.length*(3*N+7)+3) (input N row tail) (output N row tail):=by
  have h0:=append_run N row tail [] h
  simp only [List.append_nil] at h0
  let out:=(row.flatMap Recount.addrWire).reverse
  have h1:TM2.step machine (cfg .next tail [] out (List.replicate N false) [])=
      some (cfg .terminal tail [] out (List.replicate N false) []):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners,go]
  have h2:TM2.step machine (cfg .terminal tail [] out (List.replicate N false) [])=
      some (cfg .done tail [] (false::out) (List.replicate N false) []):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go];funext j;cases j with
    | rank j=>cases j <;> rfl
    | _=>rfl
  have h3:TM2.step machine (cfg .done tail [] (false::out) (List.replicate N false) [])=some (output N row tail):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,output,PrefixRankAppend.wire,List.reverse_append,out]
  have hh:=ticks_join (ticks_join (ticks_join h0 (ticks_one h1)) (ticks_one h2)) (ticks_one h3)
  have he:row.length*(3*N+7)+1+1+1=row.length*(3*N+7)+3:=by omega
  rw [he] at hh
  exact hh
end SharpSparseBases.Algorithm.Binary.TwoDenseRankRow
