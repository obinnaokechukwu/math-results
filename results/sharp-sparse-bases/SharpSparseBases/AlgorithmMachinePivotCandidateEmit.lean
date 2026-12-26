module
public import SharpSparseBases.AlgorithmMachinePivotSelectionGuard
public import SharpSparseBases.AlgorithmMachineBoxConcat
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Actual repeated pivot selection, conversion to canonical last mask,
positive-choice guard, physical row/middle/last concatenation and
conditional framed candidate prepend. The original source distinguishes
empty candidate (none) from a nonempty chosen column set. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCandidateEmit
open SharpSparseBases.Algorithm
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | loop (b:PivotRoundLoop.Bank) | selected (b:PivotSelectedColumns.Bank)
  | box (b:BoxConcat.Bank) | guardSaved | emit (b:FieldEmit.Bank) | queue
deriving DecidableEq, Repr, Fintype
inductive Phase | loop (p:PivotRoundLoop.Phase) | selected (p:PivotSelectedColumns.Phase)
  | guard (p:WordNonzero.Phase) | box (p:BoxConcat.Phase) | emit (p:FieldEmit.Phase) | marker | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def loopLayout:Layout PivotRoundLoop.Alphabet Alphabet:=⟨⟨Bank.loop,fun _ _ h=>Bank.loop.inj h⟩,fun _=>Equiv.refl Bool⟩
def selectSlot:PivotSelectedColumns.Bank→Bank
  | .reversed=>.loop .choices | .out=>.box (.part 2) | b=>.selected b
def selectLayout:Layout PivotSelectedColumns.Alphabet Alphabet:=
  ⟨⟨selectSlot,by intro a b h;cases a <;> cases b <;> simp_all [selectSlot]⟩,fun _=>Equiv.refl Bool⟩
def guardSlot:WordNonzero.Bank→Bank | .word=>.box (.part 2) | .saved=>.guardSaved
def guardLayout:Layout WordNonzero.Alphabet Alphabet:=
  ⟨⟨guardSlot,by intro a b h;cases a <;> cases b <;> simp_all [guardSlot]⟩,fun _=>Equiv.refl Bool⟩
def boxLayout:Layout BoxConcat.Alphabet Alphabet:=⟨⟨Bank.box,fun _ _ h=>Bank.box.inj h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank
  | .word=>.box .out | .out=>.queue | b=>.emit b
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> simp_all [emitSlot]⟩,fun _=>Equiv.refl Bool⟩
def guardNext (r:Register):Phase:=if r.getD false then .box (.take 2 .move) else .done
noncomputable def machine:Phase→Stmt
  | .loop p=>relocate loopLayout Phase.loop (fun _=>.selected (.reverse .move)) (PivotRoundLoop.machine p)
  | .selected p=>relocate selectLayout Phase.selected (fun _=>.guard (.scan false)) (PivotSelectedColumns.controller p)
  | .guard p=>relocate guardLayout Phase.guard guardNext (WordNonzero.machine p)
  | .box p=>relocate boxLayout Phase.box (fun _=>.emit .read) (BoxConcat.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .queue (fun _=>true) (.goto fun _=>.done)
  | .done=>.load (fun _=>none) .halt
def cfg (p:Option Phase) (r:Register) (s:Store):Cfg:=⟨p,r,s⟩
def owners (loop:PivotRoundLoop.Store) (occ row mid tail:List Bool):Store
  | .loop b=>loop b | .selected .occupancy=>occ
  | .box (.part i)=> (![row,mid,[]]:Fin 3→List Bool) i
  | .queue=>tail | _=>[]
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | loop p=>rw [machine,relocate_calls];exact PivotRoundLoop.stack_calls p
  | selected p=>rw [machine,relocate_calls];exact (PivotSelectedColumns.stack_calls p).trans (by decide)
  | guard p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | box p=>rw [machine,relocate_calls];exact (BoxConcat.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls p).trans (by decide)
  | _=>decide
theorem childRun {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    (sym:∀k,e.symbols k=Equiv.refl Bool)
    {n} {p:P} {r v:Register} {a b:K→List Bool} {s:Store}
    (h:Ticks (TM2.step child) n ⟨some p,r,a⟩ ⟨none,v,b⟩)
    (ha:Related e tag finish ⟨some p,r,a⟩ (cfg (some (tag p)) r s)):
    ∃t:Store,Ticks (TM2.step machine) n (cfg (some (tag p)) r s) (cfg (some (finish v)) v t) ∧
      (∀k,t (e.slot k)=b k) ∧ (∀j,(∀k,j≠e.slot k)→t j=s j):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next e tag finish child machine code h ha
  refine ⟨t,ht,?_,hf⟩
  intro k
  have H:=congrFun hp k
  change List.map (e.symbols k).symm _=_ at H
  rw [sym] at H
  simpa using H
set_option linter.unusedSimpArgs false in
theorem encoded_emit {C N:ℕ} (allowed:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (d S P s B W D:ℕ) (row mid tail:List Bool)
    (hs:0<s) (hD:0<D) (hsP:s≤P) (hC:C≤P) (hm:allowed.card≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hB:B+allowed.card*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S):
    let w:=AxisCompactWidth.pivotWidth d S P
    let ys:=allowed.sort (·≤·)
    let ms:=ys.map marks
    let bs:=pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) ∅ (PivotInteger.columns D W ms)
    let cols:=chosenColumns ys bs
    let box:=row++mid++Bitmap.mask cols
    ∃t≤P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(row.length+mid.length+N)+13+
        (3*(row.length+mid.length+N)+5)+2,∃out:Cfg,
      Ticks (TM2.step machine) t
        (cfg (some (.loop .next)) none (owners (PivotRoundLoop.ready ms ∅ w s B W []) (Bitmap.mask allowed) row mid tail)) out ∧
      out.l=none ∧ out.stk .queue=(if cols.Nonempty then true::FieldParse.wire box++tail else tail):=by
  intro w ys ms bs cols box
  let initial:=owners (PivotRoundLoop.ready ms ∅ w s B W []) (Bitmap.mask allowed) row mid tail
  have hm':ms.length=allowed.card:=by simp [ms,ys]
  obtain ⟨t,ht,V,B',h0⟩:=PivotRoundLoop.encoded_source ms ∅ d S P s B W D hs hD hsP hC
    (by rw [hm'];exact hm) hW (by rw [hm'];exact hB)
  change t≤P*PivotRoundLoop.roundBound C P w P+2 at ht
  have hrel:Related loopLayout Phase.loop (fun _=>.selected (.reverse .move))
      (PivotRoundLoop.cfg (some .next) none (PivotRoundLoop.ready ms ∅ w s B W []))
      (cfg (some (.loop .next)) none initial):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun loopLayout Phase.loop (fun _=>.selected (.reverse .move)) PivotRoundLoop.machine
    (fun _=>rfl) (fun _=>rfl) h0 hrel
  have hbs:bs.length=allowed.card:=by simp [bs,pivotSelect_length,PivotInteger.columns,hm']
  obtain ⟨n,hn,h1⟩:=PivotSelectedColumns.encoded_selected allowed bs hbs
  have hr1:Related selectLayout Phase.selected (fun _=>.guard (.scan false))
      (PivotSelectedColumns.cfg (some (.reverse .move)) none bs.reverse [] (Bitmap.mask allowed) [] [])
      (cfg (some (.selected (.reverse .move))) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | reversed=>exact p1 .choices
    | _=>exact f1 _ (by intro j h;cases h)
  obtain ⟨a2,r2,p2,f2⟩:=childRun selectLayout Phase.selected (fun _=>.guard (.scan false))
    PivotSelectedColumns.controller (fun _=>rfl) (fun _=>rfl) h1 hr1
  have h2:=WordNonzero.encoded (Bitmap.mask cols) none
  have hr2:Related guardLayout Phase.guard guardNext
      (WordNonzero.cfg (some (.scan false)) none (Bitmap.mask cols) [])
      (cfg (some (.guard (.scan false))) none a2):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | word=>exact p2 .out
    | saved=>exact (f2 _ (by intro k;cases k <;> decide)).trans (f1 _ (by intro k h;cases h))
  obtain ⟨a3,r3,p3,f3⟩:=childRun guardLayout Phase.guard guardNext WordNonzero.machine (fun _=>rfl) (fun _=>rfl) h2 hr2
  have hq:a3 .queue=tail:=by
    rw [f3 _ (by intro k;cases k <;> decide),f2 _ (by intro k;cases k <;> decide)]
    exact f1 _ (by intro k h;cases h)
  have hrow:a3 (.box (.part 0))=row:=by
    rw [f3 _ (by intro k;cases k <;> decide),f2 _ (by intro k;cases k <;> decide)]
    exact f1 _ (by intro k h;cases h)
  have hmid:a3 (.box (.part 1))=mid:=by
    rw [f3 _ (by intro k;cases k <;> decide),f2 _ (by intro k;cases k <;> decide)]
    exact f1 _ (by intro k h;cases h)
  have hpre:=ticks_join (ticks_join r1 r2) r3
  rw [PivotSelectedColumns.mask_any] at hpre
  by_cases h:cols.Nonempty
  · simp [h,guardNext] at hpre
    have hbox:=BoxConcat.encoded row mid (Bitmap.mask cols) (some true)
    have hr3:Related boxLayout Phase.box (fun _=>.emit .read)
        (BoxConcat.input row mid (Bitmap.mask cols) (some true))
        (cfg (some (.box (.take 2 .move))) (some true) a3):=by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | part i=>
        fin_cases i
        · exact hrow
        · exact hmid
        · exact p3 .word
      | _=>
        exact (f3 _ (by intro k;cases k <;> decide)).trans
          ((f2 _ (by intro k;cases k <;> decide)).trans (f1 _ (by intro k h;cases h)))
    obtain ⟨a4,r4,p4,f4⟩:=childRun boxLayout Phase.box (fun _=>.emit .read) BoxConcat.machine (fun _=>rfl) (fun _=>rfl) hbox hr3
    have hemit:=FieldEmit.encoded_field box tail none
    have hr4:Related emitLayout Phase.emit (fun _=>.marker)
      (FieldEmit.cfg (some .read) none box [] [] tail) (cfg (some (.emit .read)) none a4):=by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | word=>exact p4 .out
      | out=>exact (f4 _ (by intro k h;cases h)).trans hq
      | _=>
        exact (f4 _ (by intro k h;cases h)).trans ((f3 _ (by intro k;cases k <;> decide)).trans
         ((f2 _ (by intro k;cases k <;> decide)).trans (f1 _ (by intro k h;cases h))))
    obtain ⟨a5,r5,p5,f5⟩:=childRun emitLayout Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl) (fun _=>rfl) hemit hr4
    let a6:=Function.update a5 .queue (true::a5 .queue)
    have h6:TM2.step machine (cfg (some .marker) none a5)=some (cfg (some .done) none a6):=rfl
    have h7:TM2.step machine (cfg (some .done) none a6)=some (cfg none none a6):=rfl
    have hrun:=ticks_join (ticks_join (ticks_join (ticks_join hpre r4) r5) (ticks_one h6)) (ticks_one h7)
    refine ⟨_,?_,_,hrun,rfl,?_⟩
    · have hj:box.length=row.length+mid.length+N:=by simp [box,Bitmap.mask_length,Nat.add_assoc]
      rw [hj,Bitmap.mask_length];omega
    · simp only [h,ite_true]
      change true::a5 .queue=true::(FieldParse.wire box++tail)
      rw [show a5 .queue=FieldParse.wire box++tail from p5 .out]
  · simp [h,guardNext] at hpre
    have h4:TM2.step machine (cfg (some .done) (some false) a3)=some (cfg none none a3):=rfl
    refine ⟨_,?_,_,ticks_join hpre (ticks_one h4),rfl,?_⟩
    · simp only [Bitmap.mask_length] at *
      omega
    · simp only [h,ite_false]
      exact hq
open WeightedGreedy
set_option linter.unusedSimpArgs false in
theorem encoded_source_candidate {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]
    (order:∀ i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R)
    (S P s B W D:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ) (tail:List Bool)
    (hs:0<s) (hquota:s≤R-1) (hD:0<D) (hsP:s≤P) (hC:C≤P) (hN:N≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hB:B+(rawPivotColumns F p z).card*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S)
    (hbase:(B:ℚ)/D=(topRows (pivotIntersection F z p) p s).card+∑ i,costMid i)
    (hlast:(W:ℚ)/D=costLast):
    let w:=AxisCompactWidth.pivotWidth d S P
    let rows:=topRows (pivotIntersection F z p) p s
    let allowed:=rawPivotColumns F p z
    let ms:=(allowed.sort (·≤·)).map (pivotColumnMarks E z rows)
    let row:=Bitmap.mask rows
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let expected:=match pivotCandidate E F z p s costMid costLast with
      | none=>tail
      | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail
    ∃t≤P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(row.length+mid.length+N)+13+
        (3*(row.length+mid.length+N)+5)+2,∃out:Cfg,
      Ticks (TM2.step machine) t
        (cfg (some (.loop .next)) none (owners (PivotRoundLoop.ready ms ∅ w s B W []) (Bitmap.mask allowed) row mid tail)) out ∧
      out.l=none ∧ out.stk .queue=expected:=by
  intro w rows allowed ms row mid expected
  have hm:allowed.card≤P:=(by simpa using Finset.card_le_univ allowed : allowed.card≤N).trans hN
  obtain ⟨t,ht,out,hr,hl,ho⟩:=encoded_emit allowed (pivotColumnMarks E z rows) d S P s B W D row mid tail hs hD hsP hC hm hW hB
  refine ⟨t,ht,out,hr,hl,?_⟩
  let ys:=allowed.sort (·≤·)
  let marks:=pivotColumnMarks E z rows
  let c:ℚ:=(rows.card:ℚ)+∑ i,costMid i
  let cs:=ys.map fun y=>(costLast,marks y)
  let bs:=pivotSelect (1/(s:ℚ)) c ∅ cs
  let cols:=chosenColumns ys bs
  have hcols:PivotInteger.columns D W ms=cs:=by
    simp [PivotInteger.columns,ms,cs,ys,marks,List.map_map,Function.comp_def,hlast]
  have he:out.stk .queue=(if cols.Nonempty then true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order)
      (⟨rows,fun i=>{z i},cols⟩:GridBox R N Z))++tail else tail):=by
    rw [GreedyBox.boxMask_order]
    change out.stk .queue=(if cols.Nonempty then true::FieldParse.wire (row++mid++Bitmap.mask cols)++tail else tail)
    change out.stk .queue=(if (chosenColumns ys (pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) ∅ (PivotInteger.columns D W ms))).Nonempty then
      true::FieldParse.wire (row++mid++Bitmap.mask (chosenColumns ys (pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) ∅ (PivotInteger.columns D W ms))))++tail else tail) at ho
    rw [hbase,hcols] at ho
    exact ho
  have hpos:0<(1/(s:ℚ)):=by positivity
  have hp1:1/(s:ℚ)≤1:=by
    have hh:(1:ℚ)≤s:=by exact_mod_cast hs
    exact div_le_one_of_le₀ hh (by positivity)
  have hc:0≤c:=by rw [show c=(B:ℚ)/D from hbase.symm];positivity
  have hw:0≤costLast:=by rw [←hlast];positivity
  have hg:cols.Nonempty↔0<pivotCoverage (1/(s:ℚ)) ∅ cs:=
    PivotSelectedColumns.selected_nonempty_iff ys marks (Finset.sort_nodup _ _) (1/(s:ℚ)) c costLast hpos hp1 hc hw
  rw [he]
  change (if cols.Nonempty then _ else _) = expected
  unfold expected
  unfold pivotCandidate
  change _=(match (if s=0 ∨ s>R-1 ∨ pivotCoverage (1/(s:ℚ)) ∅ cs≤0 then none else
      some (⟨⟨rows,fun i=>{z i},cols⟩,pivotMarksOf marks cols,gridBoxCost costMid costLast ⟨rows,fun i=>{z i},cols⟩⟩:
        Trial (Fin C) (GridBox R N Z))) with
      | none=>tail
      | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail)
  by_cases h:0<pivotCoverage (1/(s:ℚ)) ∅ cs
  · have hh:cols.Nonempty:=hg.mpr h
    simp only [hs.ne',not_lt.mpr hquota,not_le.mpr h,or_false,false_or,hh,ite_true,ite_false]
  · have hh:¬cols.Nonempty:=fun hne=>h (hg.mp hne)
    simp only [hs.ne',not_lt.mpr hquota,le_of_not_gt h,or_false,false_or,hh,ite_true,ite_false,or_true]
end SharpSparseBases.Algorithm.Binary.PivotCandidateEmit
