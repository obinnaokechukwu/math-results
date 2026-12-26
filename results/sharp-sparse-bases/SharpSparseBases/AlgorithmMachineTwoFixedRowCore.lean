module
public import SharpSparseBases.AlgorithmMachineTwoTableSource
public import SharpSparseBases.AlgorithmMachineTwoDirectSingletonLoop
public import SharpSparseBases.AlgorithmMachineCompactCopy

/-! Actual fixed row from original compact rank table. Retain unary x,
zero template and original table; charge two copies of x and the row
zero template, decode the row and set exactly that row's membership bit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFixedRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
inductive Bank | x | zero | copyWork | read (j:TwoTableRead.Bank) | set (j:MaskRankSet.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (mode:Fin 3) (p:CompactCopy.Phase) | read (p:TwoTableRead.Phase)
  | set (p:MaskRankSet.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def tableOwner:Bank:=.read (.packet .source)
def ranksOwner:Bank:=.read (.packet .first)
def rowOwner:Bank:=.set .mask
def copySlot (mode:Fin 3):CompactCopy.Bank→Bank
  | .source=>if mode=2 then .zero else .x
  | .work=>.copyWork
  | .out=>if mode=0 then .read .index else if mode=1 then .set .index else rowOwner
def copyLayout (mode:Fin 3):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot mode,by fin_cases mode <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readLayout:Layout TwoTableRead.Alphabet Alphabet:=
  ⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def setLayout:Layout MaskRankSet.Alphabet Alphabet:=
  ⟨⟨Bank.set,fun _ _ h=>Bank.set.inj h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (mode:Fin 3):Phase:=if mode=0 then .copy 1 .take else if mode=1 then .copy 2 .take else .read .next
def machine:Phase→Stmt
  | .copy mode p=>relocate (copyLayout mode) (Phase.copy mode) (fun _=>afterCopy mode) (CompactCopy.machine p)
  | .read p=>relocate readLayout Phase.read (fun _=>.set .index) (TwoTableRead.machine p)
  | .set p=>relocate setLayout Phase.set (fun _=>.done) (MaskRankSet.machine p)
  | .done=>.halt
def owners (x zero idxRead table ranks idxSet row:List Bool):Bank→List Bool
  | .x=>x | .zero=>zero | .copyWork=>[]
  | .read j=>TwoTableRead.owners idxRead table [] ranks j
  | .set j=>MaskRankSet.owners idxSet row [] j
def cfg (q:Option Phase) (x zero idxRead table ranks idxSet row:List Bool):Cfg:=
  ⟨q,none,owners x zero idxRead table ranks idxSet row⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy mode p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | read p=>rw [machine,relocate_calls];exact TwoTableRead.stack_calls p
  | set p=>rw [machine,relocate_calls];exact (MaskRankSet.stack_calls p).trans (by decide)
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
set_option linter.unusedSimpArgs false
theorem copy_read (x zero table:List Bool):
    Ticks (TM2.step machine) (2*x.length+3)
      (cfg (some (.copy 0 .take)) x zero [] table [] [] [])
      (cfg (some (.copy 1 .take)) x zero x table [] [] []):=by
  have h:=CompactCopy.encoded_copy x [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout 0) (Phase.copy 0) (.copy 1 .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,TwoTableRead.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,TwoTableRead.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | read j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem copy_index (x zero table:List Bool):
    Ticks (TM2.step machine) (2*x.length+3)
      (cfg (some (.copy 1 .take)) x zero x table [] [] [])
      (cfg (some (.copy 2 .take)) x zero x table [] x []):=by
  have h:=CompactCopy.encoded_copy x [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout 1) (Phase.copy 1) (.copy 2 .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,MaskRankSet.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,MaskRankSet.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | set j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem copy_zero (x zero table:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy 2 .take)) x zero x table [] x [])
      (cfg (some (.read .next)) x zero x table [] x zero):=by
  have h:=CompactCopy.encoded_copy zero [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout 2) (Phase.copy 2) (.read .next) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,rowOwner,cfg,owners,MaskRankSet.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,rowOwner,owners,MaskRankSet.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | set j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
end SharpSparseBases.Algorithm.Binary.TwoFixedRow
