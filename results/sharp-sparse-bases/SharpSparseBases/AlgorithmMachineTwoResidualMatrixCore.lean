module
public import SharpSparseBases.AlgorithmMachineTwoResidualRow

/-! Repeated physical row filtering: renew working residual bitmap and
zero union from retained owners, run exact row filter, and accumulate
the row union in reverse output. No supplied compact target blocks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | rows | maskOrig | copyWork | revI | child (j:TwoResidualRow.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | head | copy (isMask:Bool) (p:CompactCopy.Phase) | row (p:TwoResidualRow.Phase)
  | retire (p:ReverseMove.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def widthOwner:Bank:=.child (.child .width)
def unionOwner:Bank:=.child (.child .unionWord)
def copySlot (isMask:Bool):CompactCopy.Bank→Bank
  | .source=>if isMask then .maskOrig else widthOwner
  | .work=>.copyWork
  | .out=>if isMask then .child .mask else unionOwner
def copyLayout (isMask:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot isMask,by cases isMask <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def rowLayout:Layout TwoResidualRow.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def retireSlot:ReverseMove.Bank→Bank
  | .word=>unionOwner | .out=>.revI
def retireLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨retireSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (isMask:Bool):Phase:=if isMask then .copy false .take else .row .head
def machine:Phase→Stmt
  | .head=>.pop .rows (fun _ b=>b) (.branch Option.isSome
      (.load (fun _=>none) (.goto fun _=>.copy true .take)) (.goto fun _=>.done))
  | .copy isMask p=>relocate (copyLayout isMask) (Phase.copy isMask) (fun _=>afterCopy isMask) (CompactCopy.machine p)
  | .row p=>relocate rowLayout Phase.row (fun _=>.retire .move) (TwoResidualRow.machine p)
  | .retire p=>relocate retireLayout Phase.retire (fun _=>.head) (ReverseMove.machine p)
  | .done=>.halt
def owners (rows maskOrig mask src width union out revI:List Bool):Bank→List Bool
  | .rows=>rows | .maskOrig=>maskOrig | .revI=>revI | .copyWork=>[]
  | .child j=>TwoResidualRow.owners mask src width union out j
def cfg (q:Option Phase) (rows maskOrig mask src width union out revI:List Bool):Cfg:=
  ⟨q,none,owners rows maskOrig mask src width union out revI⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | copy sel p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | row p=>rw [machine,relocate_calls];exact TwoResidualRow.calls p
  | retire p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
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
set_option linter.unusedSimpArgs false in
theorem start (rows mask src width out revI:List Bool):
    Ticks (TM2.step machine) 1 (cfg (some .head) (false::rows) mask [] src width [] out revI)
      (cfg (some (.copy true .take)) rows mask [] src width [] out revI):=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
  funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem copy_mask (rows mask src width out revI:List Bool):
    Ticks (TM2.step machine) (2*mask.length+3)
      (cfg (some (.copy true .take)) rows mask [] src width [] out revI)
      (cfg (some (.copy false .take)) rows mask mask src width [] out revI):=by
  have h:=CompactCopy.encoded_copy mask [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout true) (Phase.copy true) (.copy false .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,TwoResidualRow.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,TwoResidualRow.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | child j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_zero (rows mask src width out revI:List Bool):
    Ticks (TM2.step machine) (2*width.length+3)
      (cfg (some (.copy false .take)) rows mask mask src width [] out revI)
      (cfg (some (.row .head)) rows mask mask src width width out revI):=by
  have h:=CompactCopy.encoded_copy width [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout false) (Phase.copy false) (.row .head) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,widthOwner,unionOwner,TwoResidualRow.owners,TwoResidualBlock.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,widthOwner,unionOwner,TwoResidualRow.owners,TwoResidualBlock.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | child j=>cases j with
      | child j=>cases j <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem row_run (rows mask:List Bool) (bs:List (List Bool)) (N:ℕ) (tail out revI:List Bool)
    (hm:mask.length=bs.length) (hb:∀ b∈bs,b.length=N):
    ∃ n≤mask.length*(4*N+8)+2,
      Ticks (TM2.step machine) n
        (cfg (some (.row .head)) rows mask mask (bs.flatten++tail) (List.replicate N false) (List.replicate N false) out revI)
        (cfg (some (.retire .move)) rows mask [] tail (List.replicate N false)
          (TwoResidualRow.rowUnion (TwoResidualRow.keep mask bs) (List.replicate N false))
          ((TwoResidualRow.keep mask bs).flatten.reverse++out) revI):=by
  obtain ⟨n,hn,h⟩:=TwoResidualRow.all mask bs N (List.replicate N false) tail out hm (by simp) hb
  refine ⟨n,hn,?_⟩
  apply stage rowLayout Phase.row (.retire .move) TwoResidualRow.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (TwoResidualRow.owners mask (bs.flatten++tail) (List.replicate N false) (List.replicate N false) out j).map id=_
    simp [TwoResidualRow.cfg]
  · funext j
    change (TwoResidualRow.owners [] tail (List.replicate N false)
      (TwoResidualRow.rowUnion (TwoResidualRow.keep mask bs) (List.replicate N false))
      ((TwoResidualRow.keep mask bs).flatten.reverse++out) j).map id=_
    simp [TwoResidualRow.cfg]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
set_option linter.unusedSimpArgs false in
theorem retire (rows mask src width union out revI:List Bool):
    Ticks (TM2.step machine) (union.length+2)
      (cfg (some (.retire .move)) rows mask [] src width union out revI)
      (cfg (some .head) rows mask [] src width [] out (union.reverse++revI)):=by
  have h:=ReverseMove.encoded union revI none
  apply stage retireLayout Phase.retire .head ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,retireLayout,retireSlot,cfg,owners,unionOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners]
  · funext j;cases j <;> simp [project,retireLayout,retireSlot,owners,unionOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.owners]
  · intro j hj;cases j with
    | child j=>cases j with
      | child j=>cases j <;> first | rfl | exact (hj .word rfl).elim
      | _=>rfl
    | revI=>exact (hj .out rfl).elim
    | _=>rfl
end SharpSparseBases.Algorithm.Binary.TwoResidualMatrix
