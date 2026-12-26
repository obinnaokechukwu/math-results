module
public import SharpSparseBases.AlgorithmMachinePivotCandidateEmit
public import SharpSparseBases.AlgorithmMachinePivotFilterSource
import Mathlib.Tactic

/-! Actual all-column marked records and occupancy mask to one source
pivot candidate. The occupancy mask is physically copied into the
filter; the filtered record queue is aliased directly to the repeated
selector's literal suffix owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotFilteredCandidate
open SharpSparseBases.Algorithm WeightedGreedy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | filter (b:PivotFilterMarks.Bank) | emit (b:PivotCandidateEmit.Bank) | work
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p:CompactCopy.Phase) | filter (p:PivotFilterMarks.Phase) | enter | emit (p:PivotCandidateEmit.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def occupancy:Bank:=.emit (.selected .occupancy)
def queue:Bank:=.emit (.loop (.core .queue))
def copySlot:CompactCopy.Bank→Bank | .source=>occupancy | .work=>.work | .out=>.filter .flags
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> simp_all [copySlot,occupancy]⟩,fun _=>Equiv.refl Bool⟩
def filterSlot:PivotFilterMarks.Bank→Bank
  | .queue .out=>queue | b=>.filter b
def filterInv:Bank→PivotFilterMarks.Bank
  | .filter b=>b | .emit (.loop (.core .queue))=>.queue .out | _=>.flags
theorem filter_inj:Function.Injective filterSlot:=by
  apply Function.LeftInverse.injective (g:=filterInv)
  intro b;cases b with | queue k=>cases k <;> rfl | _=>rfl
def filterLayout:Layout PivotFilterMarks.Alphabet Alphabet:=
  ⟨⟨filterSlot,filter_inj⟩,fun _=>Equiv.refl Bool⟩
def emitLayout:Layout PivotCandidateEmit.Alphabet Alphabet:=⟨⟨Bank.emit,fun _ _ h=>Bank.emit.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.filter .next) (CompactCopy.machine p)
  | .filter p=>relocate filterLayout Phase.filter (fun _=>.enter) (PivotFilterMarks.machine p)
  | .enter=>.load (fun _=>none) (.goto fun _=>.emit (.loop .next))
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.done) (PivotCandidateEmit.machine p)
  | .done=>.load (fun _=>none) .halt
def cfg (p:Option Phase) (r:Register) (s:Store):Cfg:=⟨p,r,s⟩
def owners (filter:PivotFilterMarks.Bank→List Bool) (emit:PivotCandidateEmit.Store):Store
  | .filter (.queue .out)=>[] | .filter b=>filter b | .emit b=>emit b | .work=>[]
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | filter p=>rw [machine,relocate_calls];exact (PivotFilterMarks.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact PivotCandidateEmit.stack_calls p
  | enter=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]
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
theorem encoded_source_filter_candidate {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]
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
    let row:=Bitmap.mask rows
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let allMarks:=List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y)
    let expected:=match pivotCandidate E F z p s costMid costLast with
      | none=>tail
      | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail
    ∃t≤2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(row.length+mid.length+N)+13+
        (3*(row.length+mid.length+N)+5)+2)+2,∃out:Cfg,
      Ticks (TM2.step machine) t
        (cfg (some (.copy .take)) none (owners (PivotFilterMarks.owners [] (TrialList.queueWire allMarks) [] [false] [false])
          (PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s B W []) (Bitmap.mask allowed) row mid tail))) out ∧
      out.l=none ∧ out.stk (.emit .queue)=expected:=by
  intro w rows allowed row mid allMarks expected
  let e0:=PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s B W []) (Bitmap.mask allowed) row mid tail
  let f0:=PivotFilterMarks.owners [] (TrialList.queueWire allMarks) [] [false] [false]
  let start:=owners f0 e0
  have hcopy:=CompactCopy.encoded_copy (Bitmap.mask allowed) [] none
  simp only [List.append_nil,Bitmap.mask_length] at hcopy
  have hrel:Related copyLayout Phase.copy (fun _=>.filter .next)
      (CompactCopy.cfg .take none (Bitmap.mask allowed) [] []) (cfg (some (.copy .take)) none start):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun copyLayout Phase.copy (fun _=>.filter .next) CompactCopy.machine (fun _=>rfl) (fun _=>rfl) hcopy hrel
  obtain ⟨n,hn,hfilter⟩:=PivotFilterMarks.encoded_source_filter F E z p rows
  have hrel1:Related filterLayout Phase.filter (fun _=>.enter)
      (PivotFilterMarks.cfg (some .next) none (Bitmap.mask allowed) (TrialList.queueWire allMarks) [] [false] [false])
      (cfg (some (.filter .next)) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | flags=>exact p1 .out
    | queue k=>cases k <;> exact f1 _ (by intro j;cases j <;> decide)
    | _=>exact f1 _ (by intro j;cases j <;> decide)
  obtain ⟨a2,r2,p2,f2⟩:=childRun filterLayout Phase.filter (fun _=>.enter)
    PivotFilterMarks.machine (fun _=>rfl) (fun _=>rfl) hfilter hrel1
  have henter:TM2.step machine (cfg (some .enter) (some false) a2)=some (cfg (some (.emit (.loop .next))) none a2):=rfl
  let ms:=(allowed.sort (·≤·)).map (pivotColumnMarks E z rows)
  obtain ⟨m,hm,out,hemit,hl,ho⟩:=PivotCandidateEmit.encoded_source_candidate order E F z p S P s B W D costMid costLast tail
    hs hquota hD hsP hC hN hW hB hbase hlast
  have f2' (b:PivotCandidateEmit.Bank) (hb:b≠.loop (.core .queue)):a2 (.emit b)=a1 (.emit b):=by
    apply f2
    intro k
    cases k with
    | queue k=>cases k <;> simp [filterLayout,filterSlot,queue,hb]
    | _=>simp [filterLayout,filterSlot,queue]
  have f1' (b:PivotCandidateEmit.Bank) (hb:b≠.selected .occupancy):a1 (.emit b)=e0 b:=by
    apply f1
    intro k;cases k <;> simp [copyLayout,copySlot,occupancy,hb]
  have hrel2:Related emitLayout Phase.emit (fun _=>.done)
      (PivotCandidateEmit.cfg (some (.loop .next)) none
        (PivotCandidateEmit.owners (PivotRoundLoop.ready ms ∅ w s B W []) (Bitmap.mask allowed) row mid tail))
      (cfg (some (.emit (.loop .next))) none a2):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    by_cases hq:k=.loop (.core .queue)
    · subst k
      change a2 queue=TrialList.queueWire (ms.map Bitmap.mask)
      have hh:=p2 (.queue .out)
      change a2 queue=TrialList.queueWire ((allowed.sort (·≤·)).map fun y=>Bitmap.mask (pivotColumnMarks E z rows y)) at hh
      simpa [ms,List.map_map,Function.comp_def] using hh
    · by_cases ho:k=.selected .occupancy
      · subst k;exact (f2' _ hq).trans (p1 .source)
      · have he:e0 k=PivotCandidateEmit.owners (PivotRoundLoop.ready ms ∅ w s B W []) (Bitmap.mask allowed) row mid tail k:=by
          cases k with
          | loop b=>cases b with
            | core b=>cases b with
              | queue=>exact (hq rfl).elim
              | cost b=>cases b with | inl b=>cases b <;> rfl | inr b=>rfl
              | _=>rfl
            | _=>rfl
          | box b=>cases b <;> rfl
          | selected b=>cases b <;> rfl
          | _=>rfl
        exact (f2' k hq).trans ((f1' k ho).trans he)
  rcases out with ⟨q,v,st⟩;change q=none at hl;subst q
  obtain ⟨a3,r3,p3,f3⟩:=childRun emitLayout Phase.emit (fun _=>.done)
    PivotCandidateEmit.machine (fun _=>rfl) (fun _=>rfl) hemit hrel2
  have hdone:TM2.step machine (cfg (some .done) v a3)=some (cfg none none a3):=rfl
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join (ticks_join r1 r2) (ticks_one henter)) r3) (ticks_one hdone),rfl,(p3 .queue).trans ho⟩
  change m≤P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(row.length+mid.length+N)+13+(3*(row.length+mid.length+N)+5)+2 at hm
  omega
end SharpSparseBases.Algorithm.Binary.PivotFilteredCandidate
