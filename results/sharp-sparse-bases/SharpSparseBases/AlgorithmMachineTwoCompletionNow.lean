module
public import SharpSparseBases.AlgorithmMachineTwoCompletionCompareRun
public import SharpSparseBases.AlgorithmMachineTwoDirectRound

/-! Construct a literal direct completion from current row/column
mask union fixed-row finish, or choose current itself for the terminal
empty-residual branch. All input masks retained through paid copies. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompletionNow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | current | row | col | work | union (j:Bitmap.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (mode:Fin 4) (p:CompactCopy.Phase) | union (p:Bitmap.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot (mode:Fin 4):CompactCopy.Bank→Bank
  | .source=>if mode=0 then .col else if mode=1 then .row else .current
  | .work=>.work
  | .out=>if mode=0 ∨ mode=1 then .union .right else if mode=2 then .union .left else .union .out
def copyLayout (mode:Fin 4):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot mode,by fin_cases mode <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def unionLayout:Layout Bitmap.Alphabet Alphabet:=
  ⟨⟨Bank.union,fun _ _ h=>Bank.union.inj h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (mode:Fin 4):Phase:=
  if mode=0 then .copy 1 .take else if mode=1 then .copy 2 .take else if mode=2 then .union (.first .union) else .done
def machine:Phase→Stmt
  | .copy mode p=>relocate (copyLayout mode) (Phase.copy mode) (fun _=>afterCopy mode) (CompactCopy.machine p)
  | .union p=>relocate unionLayout Phase.union (fun _=>.done) (Bitmap.machine p)
  | .done=>.halt
def owners (current row col left right out:List Bool):Bank→List Bool
  | .current=>current | .row=>row | .col=>col | .work=>[]
  | .union j=>Bitmap.owners left right [] out j
def cfg (q:Option Phase) (current row col left right out:List Bool):Cfg:=
  ⟨q,none,owners current row col left right out⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy m p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | union p=>rw [machine,relocate_calls];exact (Bitmap.stack_calls p).trans (by decide)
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
theorem col_copy (current row col:List Bool):
    Ticks (TM2.step machine) (2*col.length+3)
      (cfg (some (.copy 0 .take)) current row col [] [] [])
      (cfg (some (.copy 1 .take)) current row col [] col []):=by
  have h:=CompactCopy.encoded_copy col [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout 0) (Phase.copy 0) (.copy 1 .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,Bitmap.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,Bitmap.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | union j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem row_copy (current row col:List Bool):
    Ticks (TM2.step machine) (2*row.length+3)
      (cfg (some (.copy 1 .take)) current row col [] col [])
      (cfg (some (.copy 2 .take)) current row col [] (row++col) []):=by
  apply stage (copyLayout 1) (Phase.copy 1) (.copy 2 .take) CompactCopy.machine (fun _=>rfl)
    (CompactCopy.encoded_copy row col none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,Bitmap.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,Bitmap.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | union j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem current_copy (current row col:List Bool):
    Ticks (TM2.step machine) (2*current.length+3)
      (cfg (some (.copy 2 .take)) current row col [] (row++col) [])
      (cfg (some (.union (.first .union))) current row col current (row++col) []):=by
  have h:=CompactCopy.encoded_copy current [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout 2) (Phase.copy 2) (.union (.first .union)) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,Bitmap.owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,Bitmap.owners,CompactCopy.owners]
  · intro j hj;cases j with
    | union j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem union_run (current row col:List Bool) (h:current.length=(row++col).length):
    Ticks (TM2.step machine) (3*current.length+3)
      (cfg (some (.union (.first .union))) current row col current (row++col) [])
      (cfg (some .done) current row col [] [] (List.zipWith (Bitmap.bitOp .union) current (row++col))):=by
  apply stage unionLayout Phase.union .done Bitmap.machine (fun _=>rfl)
    (Bitmap.encoded_mask .union current (row++col) h none)
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (Bitmap.owners current (row++col) [] [] j).map id=_
    rw [List.map_id];rfl
  · funext j
    change (Bitmap.owners [] [] [] (List.zipWith (Bitmap.bitOp .union) current (row++col)) j).map id=_
    rw [List.map_id]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
theorem finish (current row col:List Bool) (h:current.length=(row++col).length):
    Ticks (TM2.step machine) (2*col.length+3+(2*row.length+3)+(2*current.length+3)+(3*current.length+3)+1)
      (cfg (some (.copy 0 .take)) current row col [] [] [])
      (cfg none current row col [] [] (List.zipWith (Bitmap.bitOp .union) current (row++col))):=by
  exact ticks_join (ticks_join (ticks_join (ticks_join (col_copy current row col) (row_copy current row col))
    (current_copy current row col)) (union_run current row col h)) (ticks_one rfl)
theorem terminal (current row col:List Bool):
    Ticks (TM2.step machine) (2*current.length+4)
      (cfg (some (.copy 3 .take)) current row col [] [] [])
      (cfg none current row col [] [] current):=by
  have h:=CompactCopy.encoded_copy current [] none
  simp only [List.append_nil] at h
  have hh:Ticks (TM2.step machine) (2*current.length+3)
      (cfg (some (.copy 3 .take)) current row col [] [] [])
      (cfg (some .done) current row col [] [] current):=by
    apply stage (copyLayout 3) (Phase.copy 3) .done CompactCopy.machine (fun _=>rfl) h
    · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,Bitmap.owners,CompactCopy.cfg,CompactCopy.owners]
    · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,Bitmap.owners,CompactCopy.owners]
    · intro j hj;cases j with
      | union j=>cases j <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
  have hlast:Ticks (TM2.step machine) 1 (cfg (some .done) current row col [] [] current) (cfg none current row col [] [] current):=ticks_one rfl
  simpa [Nat.add_assoc] using ticks_join hh hlast
end SharpSparseBases.Algorithm.Binary.TwoCompletionNow
