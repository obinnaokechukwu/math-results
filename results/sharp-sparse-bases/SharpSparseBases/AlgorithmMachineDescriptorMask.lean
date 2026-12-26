module
public import SharpSparseBases.AlgorithmMachineMarkedRowRead
public import SharpSparseBases.AlgorithmMachineWeightedMask

/-! Descriptor-specific row masks are computed from the same original
dense I and marked incidence tables. Each controller branch reads a
literal source row or a literal marked row via actual unary address
formation; four mask owners are filled and the original tables/ranks
are retained. No descriptor mask is an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorMask
open Turing ConditionalTM2 CountedStackCompiler StackLinker
open WeightedGreedy
abbrev tokens:=RowLookup.tokens
inductive Mode | plain | paired deriving DecidableEq, Repr, Fintype
inductive Bank | dense (k : DenseRowRead.Bank) | marked (k : MarkedRowRead.Bank)
 | x | y | C | c | N | tableI | tableM | mask (i : Fin 4)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | dense (m : Mode) (i : Fin 4) (p : DenseRowRead.Phase)
 | marked (m : Mode) (i : Fin 4) (p : MarkedRowRead.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def side (m : Mode) (i : Fin 4) : Bool:=match m with | .plain=>false | .paired=>decide (2 ≤ i.val)
def rowBank (m : Mode) (i : Fin 4):Bank:=if side m i then .y else .x
def isMarked (m : Mode) (i : Fin 4):Bool:=match m with | .plain=>false | .paired=>decide (i.val%2=1)
def denseSlot (m : Mode) (i : Fin 4) : DenseRowRead.Bank→Bank
 | .row=>rowBank m i
 | .horner .radix=>.N
 | .table=>.tableI
 | .out=>.mask i
 | k=>.dense k
def markedSlot (m : Mode) (i : Fin 4) : MarkedRowRead.Bank→Bank
 | .row=>rowBank m i
 | .address .radix=>.C
 | .address .digit=>.c
 | .dense (.horner .radix)=>.N
 | .dense .table=>.tableM
 | .dense .out=>.mask i
 | k=>.marked k
def denseInv : Bank→DenseRowRead.Bank
 | .x | .y=>.row
 | .N=>.horner .radix
 | .tableI=>.table
 | .mask _=>.out
 | .dense k=>k
 | _=>.row
theorem denseInv_slot (m : Mode) (i : Fin 4) : Function.LeftInverse denseInv (denseSlot m i) := by
  intro k
  cases k with
  | horner k=>cases k <;> rfl
  | row=>cases hs:side m i <;> simp [denseSlot,rowBank,hs,denseInv]
  | copyScratch | table | width | seekWork | seekRev | out=>rfl
def markedInv : Bank→MarkedRowRead.Bank
 | .x | .y=>.row | .C=>.address .radix | .c=>.address .digit
 | .N=>.dense (.horner .radix)
 | .tableM=>.dense .table | .mask _=>.dense .out
 | .marked k=>k | _=>.row
theorem markedInv_slot (m : Mode) (i : Fin 4) : Function.LeftInverse markedInv (markedSlot m i) := by
  intro k
  cases k with
  | address k=>cases k <;> rfl
  | dense k=>cases k with
    | horner k=>cases k <;> rfl
    | _=>rfl
  | row=>cases hs:side m i <;> simp [markedSlot,rowBank,hs,markedInv]
  | scratch=>rfl
def denseLayout (m : Mode) (i : Fin 4):Layout DenseRowRead.Alphabet Alphabet:=
 ⟨⟨denseSlot m i,(denseInv_slot m i).injective⟩,fun _=>Equiv.refl Bool⟩
def markedLayout (m : Mode) (i : Fin 4):Layout MarkedRowRead.Alphabet Alphabet:=
 ⟨⟨markedSlot m i,(markedInv_slot m i).injective⟩,fun _=>Equiv.refl Bool⟩

macro "splitDense" t:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| cases $t <;> try (rename_i j; cases j))
macro "splitMarked" t:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| cases $t <;> try (rename_i j; cases j <;> try (rename_i k; cases k)))
def start (m : Mode) (i : Fin 4) : Phase:=
  if isMarked m i then .marked m i (.copy .take) else .dense m i (.index .take)
def next (m : Mode) (i : Fin 4) : Phase:=
  if h:i.val+1<4 then start m ⟨i.val+1,h⟩ else .done
def machine : Phase→Stmt
 | .dense m i p=>relocate (denseLayout m i) (Phase.dense m i) (fun _=>next m i) (DenseRowRead.machine p)
 | .marked m i p=>relocate (markedLayout m i) (Phase.marked m i) (fun _=>next m i) (MarkedRowRead.machine p)
 | .done=>.halt
def owners (x y C c N : ℕ) (tableI tableM : List Bool) (mask : Fin 4→List Bool):Bank→List Bool
 | .x=>tokens x | .y=>tokens y | .C=>tokens C | .c=>tokens c | .N=>tokens N
 | .tableI=>tableI | .tableM=>tableM | .mask i=>mask i | _=>[]
def cfg (p : Phase) (x y C c N : ℕ) (tableI tableM : List Bool) (mask : Fin 4→List Bool):Cfg:=
 ⟨some p,none,owners x y C c N tableI tableM mask⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4:=by
  cases p with
  | dense m i p=>rw [machine,relocate_calls];exact DenseRowRead.stack_calls p
  | marked m i p=>rw [machine,relocate_calls];exact MarkedRowRead.stack_calls p
  | done=>decide

def rowIndex {R : ℕ} (m : Mode) (i : Fin 4) (x y : Fin R):Fin R:=if side m i then y else x
def sourceRow {R C N : ℕ} (m : Mode) (i : Fin 4) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C):List Bool:=
  let z:=rowIndex m i x y
  DenseRowRead.rowBits (if isMarked m i then markColumns (I z) (marks z) c else I z)
def onePrice {R C N : ℕ} (m : Mode) (i : Fin 4) (x y : Fin R) (c : Fin C):ℕ:=
  let z:=(rowIndex m i x y).val
  if isMarked m i then MarkedRowRead.price z C c.val N else MarkedRowRead.densePrice z N

set_option linter.unusedSimpArgs false in
theorem read_plain {R C N : ℕ} (m : Mode) (i : Fin 4) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (mask : Fin 4→List Bool)
    (h : isMarked m i=false) (hm:mask i=[]) :
    Ticks (TM2.step machine) (onePrice (N:=N) m i x y c)
      (cfg (start m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) mask)
      (cfg (next m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks)
        (Function.update mask i (sourceRow m i I marks x y c))) := by
  let z:=rowIndex m i x y
  let TI:=DenseRowRead.dense I
  let TM:=DenseRowRead.markedDense I marks
  have hh:=DenseRowRead.encoded_source_row I z
  have he:start m i=.dense m i (.index .take):=by simp [start,h]
  have hr : Related (denseLayout m i) (Phase.dense m i) (fun _=>next m i)
    (DenseRowRead.input z.val N TI) (cfg (start m i) x.val y.val C c.val N TI TM mask) := by
    refine ⟨by rw [he];rfl,rfl,?_⟩
    funext k
    cases hs:side m i <;> (splitDense k)
    all_goals
      simp [project,denseLayout,denseSlot,rowBank,cfg,owners,DenseRowRead.input,DenseRowRead.cfg,DenseRowRead.owners,LocalUnaryAddress.owners,hm,z,rowIndex,hs]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (denseLayout m i) (Phase.dense m i) (fun _=>next m i)
    DenseRowRead.machine machine (fun _=>rfl) hh hr
  have hg (k : DenseRowRead.Bank) : s (denseSlot m i k)=(DenseRowRead.output z.val N TI (DenseRowRead.rowBits (I z))).stk k := by
    have h:=congrFun hsv k;change (s (denseSlot m i k)).map id=_ at h;simpa [DenseRowRead.output,TI] using h
  have e:s=owners x.val y.val C c.val N TI TM (Function.update mask i (sourceRow m i I marks x y c)):=by
    funext k
    cases k with
    | x=>
      cases hside:side m i with
      | false=>
        have hh:=hg .row
        change s (rowBank m i)=_ at hh
        rw [rowBank,hside] at hh
        simpa [owners,z,rowIndex,hside,DenseRowRead.output,DenseRowRead.owners] using hh
      | true=>apply hsf;intro j;splitDense j <;> simp [denseLayout,denseSlot,rowBank,hside]
    | y=>
      cases hside:side m i with
      | true=>
        have hh:=hg .row
        change s (rowBank m i)=_ at hh
        rw [rowBank,hside] at hh
        simpa [owners,z,rowIndex,hside,DenseRowRead.output,DenseRowRead.owners] using hh
      | false=>apply hsf;intro j;splitDense j <;> simp [denseLayout,denseSlot,rowBank,hside]
    | N=>exact hg (.horner .radix)
    | tableI=>exact hg .table
    | mask j=>
      by_cases hj:j=i
      · subst j;simpa [denseSlot,owners,sourceRow,h,z,DenseRowRead.output,DenseRowRead.owners] using hg .out
      · have hf:=hsf (.mask j) (by intro k;splitDense k <;> cases hs:side m i <;> simp [denseLayout,denseSlot,rowBank,hs,hj])
        simpa [cfg,owners,Function.update_of_ne hj] using hf
    | dense j=>
      cases j with
      | row | table | out=>apply hsf;intro k;splitDense k <;> cases hs:side m i <;> simp [denseLayout,denseSlot,rowBank,hs]
      | horner j=>cases j with
        | radix=>apply hsf;intro k;splitDense k <;> cases hs:side m i <;> simp [denseLayout,denseSlot,rowBank,hs]
        | «prefix»=>exact hg (.horner .prefix)
        | digit=>exact hg (.horner .digit)
        | scratch=>exact hg (.horner .scratch)
        | output=>exact hg (.horner .output)
      | copyScratch=>exact hg .copyScratch
      | width=>exact hg .width
      | seekWork=>exact hg .seekWork
      | seekRev=>exact hg .seekRev
    | C | c | tableM | marked j=>apply hsf;intro k;splitDense k <;> cases hs:side m i <;> simp [denseLayout,denseSlot,rowBank,hs]
  subst s
  simpa [cfg,onePrice,h,MarkedRowRead.densePrice,z,TI,TM] using hs

-- Marked selection computes x*C+c from actual distinct unary source owners.
set_option linter.unusedSimpArgs false in
theorem read_marked {R C N : ℕ} (m : Mode) (i : Fin 4) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (mask : Fin 4→List Bool)
    (h : isMarked m i=true) (hm:mask i=[]) :
    Ticks (TM2.step machine) (onePrice (N:=N) m i x y c)
      (cfg (start m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) mask)
      (cfg (next m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks)
        (Function.update mask i (sourceRow m i I marks x y c))) := by
  let z:=rowIndex m i x y
  let TI:=DenseRowRead.dense I
  let TM:=DenseRowRead.markedDense I marks
  have hh:=MarkedRowRead.encoded_source I marks z c
  have he:start m i=.marked m i (.copy .take):=by simp [start,h]
  have hr : Related (markedLayout m i) (Phase.marked m i) (fun _=>next m i)
    (MarkedRowRead.input z.val C c.val N TM) (cfg (start m i) x.val y.val C c.val N TI TM mask) := by
    refine ⟨by rw [he];rfl,rfl,?_⟩
    funext k
    cases hs:side m i <;> cases k with
    | address j=>cases j <;> simp [project,markedLayout,markedSlot,rowBank,cfg,owners,MarkedRowRead.input,MarkedRowRead.cfg,MarkedRowRead.owners,LocalUnaryAddress.owners,hm,z,rowIndex,hs]
    | dense j=>cases j with
      | horner k=>cases k <;> simp [project,markedLayout,markedSlot,rowBank,cfg,owners,MarkedRowRead.input,MarkedRowRead.cfg,MarkedRowRead.owners,DenseRowRead.owners,LocalUnaryAddress.owners,hm,z,rowIndex,hs]
      | _=>simp [project,markedLayout,markedSlot,rowBank,cfg,owners,MarkedRowRead.input,MarkedRowRead.cfg,MarkedRowRead.owners,DenseRowRead.owners,hm,z,rowIndex,hs]
    | row | scratch=>simp [project,markedLayout,markedSlot,rowBank,cfg,owners,MarkedRowRead.input,MarkedRowRead.cfg,MarkedRowRead.owners,hm,z,rowIndex,hs]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (markedLayout m i) (Phase.marked m i) (fun _=>next m i)
    MarkedRowRead.machine machine (fun _=>rfl) hh hr
  have hg (k : MarkedRowRead.Bank) : s (markedSlot m i k)=(MarkedRowRead.output z.val C c.val N TM (DenseRowRead.rowBits (markColumns (I z) (marks z) c))).stk k := by
    have h:=congrFun hsv k;change (s (markedSlot m i k)).map id=_ at h;simpa [MarkedRowRead.output,TM] using h
  have e:s=owners x.val y.val C c.val N TI TM (Function.update mask i (sourceRow m i I marks x y c)):=by
    funext k
    cases k with
    | x=>
      cases hside:side m i with
      | false=>
        have hh:=hg .row
        change s (rowBank m i)=_ at hh
        rw [rowBank,hside] at hh
        simpa [owners,z,rowIndex,hside,MarkedRowRead.output,MarkedRowRead.owners] using hh
      | true=>apply hsf;intro j;splitMarked j <;> simp [markedLayout,markedSlot,rowBank,hside]
    | y=>
      cases hside:side m i with
      | true=>
        have hh:=hg .row
        change s (rowBank m i)=_ at hh
        rw [rowBank,hside] at hh
        simpa [owners,z,rowIndex,hside,MarkedRowRead.output,MarkedRowRead.owners] using hh
      | false=>apply hsf;intro j;splitMarked j <;> simp [markedLayout,markedSlot,rowBank,hside]
    | C=>exact hg (.address .radix)
    | c=>exact hg (.address .digit)
    | N=>exact hg (.dense (.horner .radix))
    | tableM=>exact hg (.dense .table)
    | mask j=>
      by_cases hj:j=i
      · subst j;simpa [markedSlot,owners,sourceRow,h,z,MarkedRowRead.output,MarkedRowRead.owners,DenseRowRead.owners] using hg (.dense .out)
      · have hf:=hsf (.mask j) (by intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs,hj])
        simpa [cfg,owners,Function.update_of_ne hj] using hf
    | marked j=>
      cases j with
      | address j=>cases j with
        | «prefix»=>exact hg (.address .prefix)
        | scratch=>exact hg (.address .scratch)
        | output=>exact hg (.address .output)
        | radix | digit=>apply hsf;intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs]
      | dense j=>cases j with
        | horner k=>cases k with
          | «prefix»=>exact hg (.dense (.horner .prefix))
          | digit=>exact hg (.dense (.horner .digit))
          | scratch=>exact hg (.dense (.horner .scratch))
          | output=>exact hg (.dense (.horner .output))
          | radix=>apply hsf;intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs]
        | row=>exact hg (.dense .row)
        | copyScratch=>exact hg (.dense .copyScratch)
        | width=>exact hg (.dense .width)
        | seekWork=>exact hg (.dense .seekWork)
        | seekRev=>exact hg (.dense .seekRev)
        | table | out=>apply hsf;intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs]
      | scratch=>exact hg .scratch
      | row=>apply hsf;intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs]
    | tableI | dense j=>apply hsf;intro k;splitMarked k <;> cases hs:side m i <;> simp [markedLayout,markedSlot,rowBank,hs]
  subst s
  simpa [cfg,onePrice,h,z,TI,TM] using hs
theorem read_one {R C N : ℕ} (m : Mode) (i : Fin 4) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (mask : Fin 4→List Bool)
    (hm:mask i=[]) :
    Ticks (TM2.step machine) (onePrice (N:=N) m i x y c)
      (cfg (start m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) mask)
      (cfg (next m i) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks)
        (Function.update mask i (sourceRow m i I marks x y c))) := by
  cases h:isMarked m i
  · exact read_plain m i I marks x y c mask h hm
  · exact read_marked m i I marks x y c mask h hm

def totalPrice {R C N : ℕ} (m : Mode) (x y : Fin R) (c : Fin C) : ℕ:=
  onePrice (N:=N) m 0 x y c+onePrice (N:=N) m 1 x y c+onePrice (N:=N) m 2 x y c+onePrice (N:=N) m 3 x y c+1

def input {R C N : ℕ} (m : Mode) (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (x y : Fin R) (c : Fin C):Cfg:=cfg (start m 0) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (fun _=>[])
def output {R C N : ℕ} (m : Mode) (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (x y : Fin R) (c : Fin C):Cfg:=⟨none,none,owners x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks)
      (fun i=>sourceRow m i I marks x y c)⟩

set_option linter.unusedSimpArgs false in
theorem encoded {R C N : ℕ} (m : Mode) (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C))
    (x y : Fin R) (c : Fin C):Ticks (TM2.step machine) (totalPrice (N:=N) m x y c) (input m I marks x y c) (output m I marks x y c) := by
  let row:=fun i=>sourceRow m i I marks x y c
  let f0:Fin 4→List Bool:=fun _=>[]
  let f1:=Function.update f0 0 (row 0)
  let f2:=Function.update f1 1 (row 1)
  let f3:=Function.update f2 2 (row 2)
  let f4:=Function.update f3 3 (row 3)
  have h0:=read_one m 0 I marks x y c f0 rfl
  have h1:=read_one m 1 I marks x y c f1 (by simp [f1,f0,Function.update_of_ne (by decide : (1:Fin 4)≠0)])
  have h2:=read_one m 2 I marks x y c f2 (by simp [f2,f1,f0,Function.update_of_ne (by decide : (2:Fin 4)≠1),Function.update_of_ne (by decide : (2:Fin 4)≠0)])
  have h3:=read_one m 3 I marks x y c f3 (by simp [f3,f2,f1,f0,Function.update_of_ne (by decide : (3:Fin 4)≠2),Function.update_of_ne (by decide : (3:Fin 4)≠1),Function.update_of_ne (by decide : (3:Fin 4)≠0)])
  have hf:f4=row:=by funext i;fin_cases i <;> simp [f4,f3,f2,f1,Function.update_of_ne (by decide : (0:Fin 4)≠3),Function.update_of_ne (by decide : (0:Fin 4)≠2),Function.update_of_ne (by decide : (0:Fin 4)≠1),Function.update_of_ne (by decide : (1:Fin 4)≠3),Function.update_of_ne (by decide : (1:Fin 4)≠2),Function.update_of_ne (by decide : (2:Fin 4)≠3)]
  change Ticks _ _ (input m I marks x y c) (cfg (start m 1) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) f1) at h0
  change Ticks _ _ _ (cfg (start m 2) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) f2) at h1
  change Ticks _ _ _ (cfg (start m 3) x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) f3) at h2
  change Ticks _ _ _ (cfg .done x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) f4) at h3
  rw [hf] at h3
  have he:TM2.step machine (cfg .done x.val y.val C c.val N (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) row)=some (output m I marks x y c):=rfl
  exact ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) (ticks_one he)
end SharpSparseBases.Algorithm.Binary.DescriptorMask
