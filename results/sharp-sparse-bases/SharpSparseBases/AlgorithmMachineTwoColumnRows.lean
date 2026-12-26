module
public import SharpSparseBases.AlgorithmMachineHistogramCountWord
public import SharpSparseBases.AlgorithmMachineTwoKindRead
public import SharpSparseBases.AlgorithmMachineTwoFactorRows

/-! Actual source column-record stream from a unary multiplicity table
and actual target/row membership bitmaps. The loop consumes one count
and one (first/paired) bitmap column; it creates both fields physically,
then emits the precise compact kind/count record. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoColumnRows
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | count (j : HistogramCountWord.Bank) | kind (j : TwoKindRead.Bank)
  | emit (j : WeightedMonoEmit.Bank) | out deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | count (p : HistogramCountWord.Phase) | kind (p : TwoKindRead.Phase)
  | emit (p : WeightedMonoEmit.Phase) | reverse (p : ReverseMove.Phase) | done deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def countLayout : Layout HistogramCountWord.Alphabet Alphabet :=
  ⟨⟨Bank.count,fun _ _ h=>Bank.count.inj h⟩,fun _=>Equiv.refl Bool⟩
def kindLayout : Layout TwoKindRead.Alphabet Alphabet :=
  ⟨⟨Bank.kind,fun _ _ h=>Bank.kind.inj h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot : WeightedMonoEmit.Bank→Bank
  | .degree=>.kind .out | .coeff=>.count .out | j=>.emit j
def emitLayout : Layout WeightedMonoEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot : ReverseMove.Bank→Bank | .word=>.emit .out | .out=>.out
def reverseLayout : Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨reverseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine (pair : Bool) : Phase→Stmt
  | .next=>.pop (.count .table) (fun _ x=>x) (.branch Option.isSome
      (.push (.count .table) (fun x=>x.getD false) (.goto fun _=>.count .read))
      (.goto fun _=>.reverse .move))
  | .count p=>relocate countLayout Phase.count (fun _=>.kind (.start pair)) (HistogramCountWord.machine p)
  | .kind p=>relocate kindLayout Phase.kind (fun _=>.emit .reverse) (TwoKindRead.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.next) (WeightedMonoEmit.machine p)
  | .reverse p=>relocate reverseLayout Phase.reverse (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt

structure Column where
  n : ℕ
  tx : Bool
  ax : Bool
  ty : Bool
  ay : Bool
deriving DecidableEq,Repr
def Column.kind (pair : Bool) (c : Column) : TwoPlanList.Kind :=
  if pair then .pair (TwoKindRead.kind c.tx c.ax) (TwoKindRead.kind c.ty c.ay)
  else .first (TwoKindRead.kind c.tx c.ax)
def Column.spec (pair : Bool) (c : Column):TwoPlanList.Kind×ℕ:=(c.kind pair,c.n)
def countWire (cs : List Column):List Bool:=HistogramBump.wire (cs.map Column.n)
def masks (pair : Bool) (cs : List Column) (kindWire : List Bool):TwoKindRead.Bank→List Bool :=
  TwoKindRead.owners (cs.map Column.tx) (cs.map Column.ax)
    (if pair then cs.map Column.ty else []) (if pair then cs.map Column.ay else []) kindWire
def owners (pair : Bool) (w : ℕ) (table : List Bool) (cs : List Column)
    (coeff kindWire agg out : List Bool):Bank→List Bool
  | .count j=>HistogramCountWord.owners table (bits w 0) [] [] coeff j
  | .kind j=>masks pair cs kindWire j
  | .emit j=>WeightedMonoEmit.owners [] [] [] agg j
  | .out=>out
def cfg (p : Phase) (r : Reg) (pair : Bool) (w : ℕ) (table : List Bool) (cs : List Column)
    (coeff kindWire agg out : List Bool):Cfg:=⟨some p,r,owners pair w table cs coeff kindWire agg out⟩
def input (pair : Bool) (w : ℕ) (cs : List Column) (agg : List Bool):Cfg :=
  cfg .next none pair w (countWire cs) cs [] [] agg [false]
def output (pair : Bool) (w : ℕ) (wire : List Bool):Cfg :=
  ⟨none,none,owners pair w [] [] [] [] [] wire⟩
theorem stack_calls (pair : Bool) (p : Phase):stackCalls (machine pair p)≤5 := by
  cases p with
  | count p=>rw [machine,relocate_calls];exact (HistogramCountWord.stack_calls p).trans (by decide)
  | kind p=>rw [machine,relocate_calls];exact TwoKindRead.stack_calls p
  | emit p=>rw [machine,relocate_calls];exact (WeightedMonoEmit.stack_calls p).trans (by decide)
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]

set_option linter.unusedSimpArgs false in
theorem count_run (pair : Bool) (w : ℕ) (c : Column) (cs : List Column) (agg : List Bool)
    (hn : c.n<2^w):
    Ticks (TM2.step (machine pair))
      (1+(c.n+1+(2*w+3)+(c.n*(2*w+3)+2)+(w+2)+1))
      (input pair w (c::cs) agg)
      (cfg (.kind (.start pair)) none pair w (countWire cs) (c::cs) (bits w c.n).reverse [] agg [false]) := by
  let table:=countWire (c::cs)
  have hhead : table.head?.isSome=true := by cases h:c.n <;> simp [table,countWire,HistogramBump.wire,HistogramBump.counter,h,List.replicate_succ]
  have hstep : TM2.step (machine pair) (input pair w (c::cs) agg)=
      some (cfg (.count .read) table.head? pair w table (c::cs) [] [] agg [false]) := by
    cases h:table with
    | nil=>simp [h] at hhead
    | cons x xs=>
      change TM2.step (machine pair) (cfg .next none pair w table (c::cs) [] [] agg [false])=_
      rw [h]
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,HistogramCountWord.owners,Function.update]
  have h:=HistogramCountWord.encoded_count w c.n (countWire cs) table.head? hn
  have htable : table=HistogramBump.counter c.n++countWire cs:=rfl
  have hr : Related countLayout Phase.count (fun _=>.kind (.start pair))
      (HistogramCountWord.cfg .read table.head? (HistogramBump.counter c.n++countWire cs) (bits w 0) [] [] [])
      (cfg (.count .read) table.head? pair w table (c::cs) [] [] agg [false]) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((HistogramCountWord.owners table (bits w 0) [] [] [] j)).map id=_
    rw [List.map_id,htable];rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next countLayout Phase.count (fun _=>.kind (.start pair))
    HistogramCountWord.machine (machine pair) (fun _=>rfl) h hr
  have he : u=owners pair w (countWire cs) (c::cs) (bits w c.n).reverse [] agg [false] := by
    funext j
    cases j with
    | count j=>have h:=congrFun huv j;change (u (.count j)).map id=_ at h;simpa [owners] using h
    | _=>exact huf _ (by intro q e;cases e)
  subst u
  exact ticks_join (ticks_one hstep) hu

theorem kind_run (pair : Bool) (w : ℕ) (c : Column) (cs : List Column) (agg : List Bool):
    ∃ r,Ticks (TM2.step (machine pair)) (if pair then 6 else 4)
      (cfg (.kind (.start pair)) none pair w (countWire cs) (c::cs) (bits w c.n).reverse [] agg [false])
      (cfg (.emit .reverse) r pair w (countWire cs) cs (bits w c.n).reverse (c.kind pair).wire agg [false]) := by
  have h : ∃ r,Ticks (TM2.step TwoKindRead.machine) (if pair then 6 else 4)
      ⟨some (.start pair),none,masks pair (c::cs) []⟩ ⟨none,r,masks pair cs (c.kind pair).wire⟩ := by
    cases pair
    · exact ⟨some c.ax,TwoKindRead.first_run c.tx c.ax (cs.map Column.tx) (cs.map Column.ax) [] [] none⟩
    · exact ⟨some c.ay,TwoKindRead.pair_run c.tx c.ax c.ty c.ay (cs.map Column.tx) (cs.map Column.ax)
        (cs.map Column.ty) (cs.map Column.ay) none⟩
  obtain ⟨r,h⟩:=h
  have hr : Related kindLayout Phase.kind (fun _=>.emit .reverse)
      ⟨some (.start pair),none,masks pair (c::cs) []⟩
      (cfg (.kind (.start pair)) none pair w (countWire cs) (c::cs) (bits w c.n).reverse [] agg [false]) := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (masks pair (c::cs) [] j).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next kindLayout Phase.kind (fun _=>.emit .reverse)
    TwoKindRead.machine (machine pair) (fun _=>rfl) h hr
  have he : u=owners pair w (countWire cs) cs (bits w c.n).reverse (c.kind pair).wire agg [false] := by
    funext q
    cases q with
    | kind q=>have h:=congrFun huv q;change (u (.kind q)).map id=_ at h;simpa [owners] using h
    | _=>exact huf _ (by intro j h;cases h)
  subst u
  exact ⟨r,hu⟩

theorem emit_run (pair : Bool) (w : ℕ) (c : Column) (cs : List Column) (agg : List Bool) (r : Reg):
    Ticks (TM2.step (machine pair)) (2*(c.kind pair).wire.length+w+5)
      (cfg (.emit .reverse) r pair w (countWire cs) cs (bits w c.n).reverse (c.kind pair).wire agg [false])
      (input pair w cs ((TwoFactorRows.columnWire w (c.spec pair)).reverse++agg)) := by
  let degree:=(c.kind pair).wire
  let coeff:=(bits w c.n).reverse
  let newagg:=(TwoFactorRows.columnWire w (c.spec pair)).reverse++agg
  have h:=WeightedMonoEmit.encoded_monomial degree coeff agg r
  have hr : Related emitLayout Phase.emit (fun _=>.next)
      (WeightedMonoEmit.cfg .reverse r degree coeff [] agg)
      (cfg (.emit .reverse) r pair w (countWire cs) cs coeff degree agg [false]) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners pair w (countWire cs) cs coeff degree agg [false] (emitSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next emitLayout Phase.emit (fun _=>.next)
    WeightedMonoEmit.machine (machine pair) (fun _=>rfl) h hr
  have hget (j : WeightedMonoEmit.Bank):u (emitSlot j)=(input pair w cs newagg).stk (emitSlot j) := by
    have h:=congrFun huv j;change (u (emitSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> first | exact h |
      simpa [newagg,TwoFactorRows.columnWire,Column.spec,degree,coeff,WeightedMonoEmit.owners,input,cfg,owners,emitSlot] using h
  have he : u=(input pair w cs newagg).stk := by
    funext q
    cases q with
    | count q=>cases q <;> first | exact hget .coeff | (apply huf;intro j;cases j <;> intro h <;> cases h)
    | kind q=>cases q <;> first | exact hget .degree | (apply huf;intro j;cases j <;> intro h <;> cases h)
    | emit q=>cases q <;> first | exact hget .out | exact hget .work | (apply huf;intro j;cases j <;> intro h <;> cases h)
    | out=>exact huf _ (by intro j;cases j <;> intro h <;> cases h)
  subst u
  rw [show coeff.length=w by simp [coeff,bits_length]] at hu
  exact hu

def columnPrice (pair : Bool) (w : ℕ) (c : Column):ℕ :=
  1+(c.n+1+(2*w+3)+(c.n*(2*w+3)+2)+(w+2)+1)+(if pair then 6 else 4)+
    (2*(c.kind pair).wire.length+w+5)
theorem one_column (pair : Bool) (w : ℕ) (c : Column) (cs : List Column) (agg : List Bool)
    (hn : c.n<2^w):
    Ticks (TM2.step (machine pair)) (columnPrice pair w c)
      (input pair w (c::cs) agg)
      (input pair w cs ((TwoFactorRows.columnWire w (c.spec pair)).reverse++agg)) := by
  have h:=count_run pair w c cs agg hn
  obtain ⟨r,h'⟩:=kind_run pair w c cs agg
  exact ticks_join (ticks_join h h') (emit_run pair w c cs agg r)

set_option linter.unusedSimpArgs false in
theorem finish_run (pair : Bool) (w : ℕ) (agg : List Bool):
    Ticks (TM2.step (machine pair)) (agg.length+4)
      (input pair w [] agg) (output pair w (agg.reverse++[false])) := by
  have h : TM2.step (machine pair) (input pair w [] agg)=
      some (cfg (.reverse .move) none pair w [] [] [] [] agg [false]) := by
    simp [machine,TM2.step,TM2.stepAux,input,cfg,countWire,HistogramBump.wire,owners,HistogramCountWord.owners,Function.update]
  have hm:=ReverseMove.encoded agg [false] none
  have hr : Related reverseLayout Phase.reverse (fun _=>.done)
      (ReverseMove.cfg (some .move) none agg [false])
      (cfg (.reverse .move) none pair w [] [] [] [] agg [false]) := by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((owners pair w [] [] [] [] agg [false] (reverseSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next reverseLayout Phase.reverse (fun _=>.done)
    ReverseMove.machine (machine pair) (fun _=>rfl) hm hr
  have he : u=(output pair w (agg.reverse++[false])).stk := by
    funext j
    have hget (q : ReverseMove.Bank):u (reverseSlot q)=(output pair w (agg.reverse++[false])).stk (reverseSlot q) := by
      have h:=congrFun huv q;change (u (reverseSlot q)).map id=_ at h
      rw [List.map_id] at h;cases q <;> exact h
    cases j with
    | out=>exact hget .out
    | emit j=>cases j <;> first | exact hget .word | (apply huf;intro q;cases q <;> intro h <;> cases h)
    | _=>exact huf _ (by intro q;cases q <;> intro h <;> cases h)
  subst u
  have hlast : TM2.step (machine pair) ⟨some .done,none,(output pair w (agg.reverse++[false])).stk⟩=
      some (output pair w (agg.reverse++[false])):=rfl
  have ht:=ticks_join (ticks_join (ticks_one h) hu) (ticks_one hlast)
  convert ht using 1
  omega

def rawWire (pair : Bool) (w : ℕ) (cs : List Column) : List Bool:=
  (cs.map (Column.spec pair)).flatMap (TwoFactorRows.columnWire w)
def totalPrice (pair : Bool) (w : ℕ) (cs : List Column) (agg : List Bool):ℕ :=
  (cs.map (columnPrice pair w)).sum+(rawWire pair w cs).length+agg.length+4
theorem encoded_from (pair : Bool) (w : ℕ) (cs : List Column) (agg : List Bool) (hfit : ∀ c∈cs,c.n<2^w):
    Ticks (TM2.step (machine pair)) (totalPrice pair w cs agg)
      (input pair w cs agg) (output pair w (agg.reverse++rawWire pair w cs++[false])) := by
  induction cs generalizing agg with
  | nil=>simpa [totalPrice,rawWire] using finish_run pair w agg
  | cons c cs ih=>
    have h:=one_column pair w c cs agg (hfit c (by simp))
    have h':=ih ((TwoFactorRows.columnWire w (c.spec pair)).reverse++agg) (fun x hx=>hfit x (by simp [hx]))
    have ht:=ticks_join h h'
    simpa [totalPrice,rawWire,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
theorem encoded_rows (pair : Bool) (w : ℕ) (cs : List Column) (hfit : ∀ c∈cs,c.n<2^w):
    Ticks (TM2.step (machine pair)) (totalPrice pair w cs [])
      (input pair w cs []) (output pair w (TwoFactorRows.rowsWire w (cs.map (Column.spec pair)))) := by
  simpa [rawWire,TwoFactorRows.rowsWire] using encoded_from pair w cs [] hfit

end SharpSparseBases.Algorithm.Binary.TwoColumnRows
