module
public import SharpSparseBases.AlgorithmMachineTwoOriginalReady
public import SharpSparseBases.AlgorithmMachineTwoPivotWidthTape

/-! Original direct input preparation also computes the true sufficient
pivot width, using shared original dimensions rather than preloaded words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalPivotWidth
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open SharpSparseBases.Algorithm TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
abbrev RBank:=TwoOriginalReady.Bank
abbrev WBank:=TwoPivotWidthSource.Bank
inductive Bank | ready (k:RBank) | width (k:WBank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | ready (q:TwoOriginalReady.Phase) | width (q:TwoPivotWidthSource.Phase) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def readyLayout:Layout TwoOriginalReady.Alphabet Alphabet:=
  ⟨⟨Bank.ready,fun _ _ h=>Bank.ready.inj h⟩,fun _=>Equiv.refl Bool⟩
def widthSlot (j:WBank):Bank:=
  if j=.source 3 then .ready TwoOriginalReady.NKey else
    if j=.source 4 then .ready TwoOriginalReady.CKey else .width j
def widthBack (j:Bank):WBank:=
  match j with
  | .ready k=>if k=TwoOriginalReady.NKey then .source 3 else .source 4
  | .width k=>k
theorem width_left:Function.LeftInverse widthBack widthSlot:=by
  intro j
  by_cases h3:j=.source 3
  · subst j;rfl
  · by_cases h4:j=.source 4
    · subst j;rfl
    · simp [widthBack,widthSlot,h3,h4]
def widthLayout:Layout TwoPivotWidthSource.Alphabet Alphabet:=
  ⟨⟨widthSlot,width_left.injective⟩,fun _=>Equiv.refl Bool⟩
def pivotKey:Bank:=.width (.source 7)
def machine:Phase→Stmt
  | .ready q=>relocate readyLayout .ready (fun _=>.width (TwoPivotWidthSource.entry 0)) (TwoOriginalReady.machine q)
  | .width q=>relocate widthLayout .width (fun _=>.done) (TwoPivotWidthSource.machine q)
  | .done=>.halt
def owners (s:RBank→List Bool) (w:WBank→List Bool):Bank→List Bool
  | .ready j=>s j
  | .width j=>if j=.source 3 ∨ j=.source 4 then [] else w j
def input (tab:List Bool) (N C x:ℕ):Cfg:=
  ⟨(TwoOriginalReady.input tab N C x).l.map Phase.ready,none,
    owners (TwoOriginalReady.input tab N C x).stk (fun _=>[])⟩
def output (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool):Cfg:=
  ⟨none,none,owners (TwoOriginalReady.output tab N C x M req M' I).stk (TwoPivotWidthSource.output N C).stk⟩
theorem calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | ready q=>rw [machine,relocate_calls];exact TwoOriginalReady.calls q
  | width q=>rw [machine,relocate_calls];exact (TwoPivotWidthSource.calls q).trans (by decide)
  | done=>decide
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
theorem ready_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoOriginalReady.machine) n (TwoOriginalReady.input tab N C x) (TwoOriginalReady.output tab N C x M req M' I)):
    Ticks (TM2.step machine) n (input tab N C x)
      ⟨some (.width (TwoPivotWidthSource.entry 0)),none,owners (TwoOriginalReady.output tab N C x M req M' I).stk (fun _=>[])⟩:=by
  apply stage readyLayout Phase.ready (.width (TwoPivotWidthSource.entry 0)) TwoOriginalReady.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (((TwoOriginalReady.input tab N C x).stk k).map id)=_;simp
  · funext k;change (((TwoOriginalReady.output tab N C x M req M' I).stk k).map id)=_;exact List.map_id _
  · intro j hj;cases j with | ready k=>exact False.elim (hj k rfl) | _=>rfl
theorem width_project (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (s:WBank→List Bool)
    (hN:s (.source 3)=List.replicate N false) (hC:s (.source 4)=List.replicate C false):
    project widthLayout (owners (TwoOriginalReady.output tab N C x M req M' I).stk s)=s:=by
  funext k
  change (owners (TwoOriginalReady.output tab N C x M req M' I).stk s (widthSlot k)).map id=_
  rw [List.map_id]
  by_cases h3:k=.source 3
  · subst k;exact hN.symm
  · by_cases h4:k=.source 4
    · subst k;exact hC.symm
    · simp [widthSlot,owners,h3,h4]
theorem width_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool):
    Ticks (TM2.step machine) (27+UnaryHornerCircuit.priceFrom TwoPivotWidthSource.gates 0 (TwoPivotWidthSource.seedVals N C 27)+1)
      ⟨some (.width (TwoPivotWidthSource.entry 0)),none,owners (TwoOriginalReady.output tab N C x M req M' I).stk (fun _=>[])⟩
      ⟨some .done,none,(output tab N C x M req M' I).stk⟩:=by
  apply stage widthLayout Phase.width .done TwoPivotWidthSource.machine (fun _=>rfl) (TwoPivotWidthSource.actual N C)
  · refine ⟨rfl,rfl,?_⟩
    have he:owners (TwoOriginalReady.output tab N C x M req M' I).stk (fun _=>[])=
        owners (TwoOriginalReady.output tab N C x M req M' I).stk (TwoPivotWidthSource.input N C).stk:=by
      funext k;cases k with
      | ready j=>rfl
      | width j=>cases j with
        | source i=>fin_cases i <;> rfl
        | _=>rfl
    rw [he]
    exact width_project tab N C x M req M' I _ rfl rfl
  · exact width_project tab N C x M req M' I _ rfl rfl
  · intro j hj
    cases j with
    | ready k=>rfl
    | width k=>
      by_cases h3:k=.source 3
      · subst k;rfl
      · by_cases h4:k=.source 4
        · subst k;rfl
        · exact False.elim (hj k (by simp [widthLayout,widthSlot,h3,h4]))
def price (N C x L:ℕ):ℕ:=TwoOriginalReady.price N C x L+
  (27+UnaryHornerCircuit.priceFrom TwoPivotWidthSource.gates 0 (TwoPivotWidthSource.seedVals N C 27)+1)+1
theorem encoded_source {N C:ℕ} (T:TwoTable N C N) (x:Fin N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ n≤price N C x.val tab.length,Ticks (TM2.step machine) n (input tab N C x.val) (output tab N C x.val M req M' I):=by
  intro tab M req M' I
  obtain ⟨n,hn,h⟩:=TwoOriginalReady.encoded_source T x
  have h1:=ready_run tab N C x.val M req M' I n h
  have h2:=width_run tab N C x.val M req M' I
  refine ⟨n+_+1,?_,ticks_join (ticks_join h1 h2) (ticks_one (by rfl))⟩
  dsimp [price,tab];omega
theorem output_width (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool):
    (output tab N C x M req M' I).stk pivotKey=List.replicate (TwoPivotWidthSource.width N C) false:=rfl
end SharpSparseBases.Algorithm.Binary.TwoOriginalPivotWidth
