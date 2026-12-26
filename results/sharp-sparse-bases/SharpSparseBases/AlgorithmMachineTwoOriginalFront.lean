module
public import SharpSparseBases.AlgorithmMachineTwoRankDenseTable
public import SharpSparseBases.AlgorithmMachineDirectRequestBound
public import SharpSparseBases.AlgorithmMachineTwoTemplateBits
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalFront
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | dense (k:TwoRankDenseTable.Bank) | req (k:DirectTableCell.Bank) | r | work
deriving DecidableEq,Fintype
inductive Phase | dense (q:TwoRankDenseTable.Phase) | ones (q:TwoTemplateBits.Phase)
  | copy (q:CompactCopy.Phase) | seed | req (q:DirectRequestLoop.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def table:Bank:=.dense (.packet .source)
def zeroN:Bank:=.dense (.row .zero)
def marks:Bank:=.dense .dense
def requests:Bank:=.req DirectTableCell.outputKey
def reqSlot (k:DirectTableCell.Bank):Bank:=if k=DirectTableCell.table then table else .req k
def reqBack:Bank→DirectTableCell.Bank
 | .dense (.packet .source)=>DirectTableCell.table | .req k=>k | _=>DirectTableCell.target
theorem req_left:Function.LeftInverse reqBack reqSlot:=by intro k;by_cases h:k=DirectTableCell.table <;> simp [reqBack,reqSlot,h,table]
def reqLayout:Layout DirectRequestLoop.Alphabet Alphabet:=⟨⟨reqSlot,req_left.injective⟩,fun _=>Equiv.refl Bool⟩
def denseLayout:Layout TwoRankDenseTable.Alphabet Alphabet:=⟨⟨Bank.dense,fun _ _ h=>Bank.dense.inj h⟩,fun _=>Equiv.refl Bool⟩
def onesSlot:TwoTemplateBits.Bank→Bank | .source=>zeroN | .saved=>.work | .out=>.req DirectTableCell.rowCount
def onesLayout:Layout TwoTemplateBits.Alphabet Alphabet:=⟨⟨onesSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank | .source=>.r | .work=>.work | .out=>.req DirectTableCell.target
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .dense q=>relocate denseLayout .dense (fun _=>.ones .init) (TwoRankDenseTable.machine q)
 | .ones q=>relocate onesLayout .ones (fun _=>.copy .take) (TwoTemplateBits.machine .ones q)
 | .copy q=>relocate copyLayout .copy (fun _=>.seed) (CompactCopy.machine q)
 | .seed=>.push requests (fun _=>false) (.goto fun _=>.req .nextTarget)
 | .req q=>relocate reqLayout .req (fun _=>.done) (DirectRequestLoop.machine q)
 | .done=>.halt
def owners (tab zero C M rowCount target out:List Bool):Bank→List Bool
 | .dense k=>TwoRankDenseTable.owners tab [] [] zero [] M k
 | .req k=>if k=DirectTableCell.table then [] else if k=DirectTableCell.rowCount then rowCount else if k=DirectTableCell.target then target else if k=DirectTableCell.outputKey then out else []
 | .r=>C | .work=>[]
def cfg (p:Option Phase) (tab zero C M rowCount target out:List Bool):Cfg:=
  ⟨p,none,owners tab zero C M rowCount target out⟩
def input (tab:List Bool) (N C:ℕ):Cfg:=cfg (some (.dense (.packet .next))) tab (List.replicate N false) (List.replicate C false) [] [] [] []
def output (tab:List Bool) (N C:ℕ) (M req:List Bool):Cfg:=cfg none tab (List.replicate N false) (List.replicate C false) M (List.replicate N true) [] req
theorem calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | dense q=>rw [machine,relocate_calls];exact (TwoRankDenseTable.calls q).trans (by decide)
  | ones q=>rw [machine,relocate_calls];exact (TwoTemplateBits.stack_calls .ones q).trans (by decide)
  | copy q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | req q=>rw [machine,relocate_calls];exact DirectRequestLoop.stack_calls q
  | seed | done=>simp [machine,stackCalls]
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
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
theorem dense_run (tab zero C M:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoRankDenseTable.machine) n (TwoRankDenseTable.input tab zero) (TwoRankDenseTable.output tab zero M)):
    Ticks (TM2.step machine) n (cfg (some (.dense (.packet .next))) tab zero C [] [] [] [])
      (cfg (some (.ones .init)) tab zero C M [] [] []):=by
  apply stage denseLayout Phase.dense (.ones .init) TwoRankDenseTable.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (TwoRankDenseTable.owners tab [] [] zero [] [] k).map id=_;simp [TwoRankDenseTable.input,TwoRankDenseTable.cfg]
  · funext k;change (TwoRankDenseTable.owners tab [] [] zero [] M k).map id=_;simp
  · intro j hj;cases j with | dense k=>exact False.elim (hj k rfl) | _=>rfl
set_option linter.unusedSimpArgs false in
theorem ones_run (tab zero C M:List Bool):
    Ticks (TM2.step machine) (2*zero.length+5)
      (cfg (some (.ones .init)) tab zero C M [] [] [])
      (cfg (some (.copy .take)) tab zero C M (List.replicate zero.length true) [] []):=by
  have h:=TwoTemplateBits.repeat_run .ones (Or.inr rfl) zero [] none
  simp only [decide_true,List.append_nil] at h
  apply stage onesLayout Phase.ones (.copy .take) (TwoTemplateBits.machine .ones) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,onesLayout,onesSlot,cfg,owners,TwoRankDenseTable.owners,TwoRankDenseRow.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,zeroN,DirectTableCell.rowCount,DirectTableCell.table]
  · funext k;cases k <;> simp [project,onesLayout,onesSlot,cfg,owners,TwoRankDenseTable.owners,TwoRankDenseRow.owners,TwoTemplateBits.owners,zeroN,DirectTableCell.rowCount,DirectTableCell.table]
  · intro j hj;cases j with
    | req k=>by_cases e:k=DirectTableCell.rowCount
             · subst k;exact False.elim (hj .out rfl)
             · simp [cfg,owners,e]
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_run (tab zero C M rowCount:List Bool):
    Ticks (TM2.step machine) (2*C.length+3)
      (cfg (some (.copy .take)) tab zero C M rowCount [] [])
      (cfg (some .seed) tab zero C M rowCount C []):=by
  apply stage copyLayout Phase.copy .seed CompactCopy.machine (fun _=>rfl) (CompactCopy.encoded_copy C [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,DirectTableCell.target,DirectTableCell.table,DirectTableCell.rowCount]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.owners,DirectTableCell.target,DirectTableCell.table,DirectTableCell.rowCount]
  · intro j hj;cases j with
    | req k=>by_cases e:k=DirectTableCell.target
             · subst k;exact False.elim (hj .out rfl)
             · simp [cfg,owners,e]
    | _=>rfl
theorem seed_run (tab zero C M rowCount:List Bool):
    Ticks (TM2.step machine) 1 (cfg (some .seed) tab zero C M rowCount C [])
      (cfg (some (.req .nextTarget)) tab zero C M rowCount C [false]):=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,requests]
  funext j
  by_cases he:j=.req DirectTableCell.outputKey
  · subst j;rfl
  · rw [Function.update_of_ne he]
    cases j with
    | req k=>have hk:k≠DirectTableCell.outputKey:=fun h=>he (congrArg Bank.req h);simp [owners,hk]
    | _=>rfl
theorem req_project (tab zero C M:List Bool) (N a:ℕ) (out:List Bool):
    project reqLayout (owners tab zero C M (List.replicate N true) (List.replicate a false) out)=DirectTableCell.owners tab 0 a N out:=by
  funext k
  change (owners tab zero C M (List.replicate N true) (List.replicate a false) out (reqSlot k)).map id=_
  rw [List.map_id]
  cases k with
  | row k=>cases k with
    | packet k=>cases k <;> rfl
    | _=>rfl
  | lookup k=>cases k <;> rfl
  | cell k=>cases k with
    | field k=>cases k <;> rfl
    | _=>rfl
  | _=>rfl
theorem req_run (tab zero C M req:List Bool) (N a n:ℕ)
    (h:Ticks (TM2.step DirectRequestLoop.machine) n (DirectRequestLoop.input tab N a) (DirectRequestLoop.output tab N req)):
    Ticks (TM2.step machine) n
      (cfg (some (.req .nextTarget)) tab zero C M (List.replicate N true) (List.replicate a false) [false])
      (cfg (some .done) tab zero C M (List.replicate N true) [] req):=by
  apply stage reqLayout Phase.req .done DirectRequestLoop.machine (fun _=>rfl) h
  · exact ⟨rfl,rfl,req_project tab zero C M N a [false]⟩
  · exact req_project tab zero C M N 0 req
  · intro j hj;cases j with
    | req k=>by_cases he:k=DirectTableCell.table
             · subst k;rfl
             · exact False.elim (hj k (by simp [reqLayout,reqSlot,he]))
    | _=>rfl
def price (N C L:ℕ):ℕ:=TwoRankDenseTable.price N N C L+2*N+5+2*C+3+1+DirectRequestLoop.clock N C N L+1
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem encoded_source {N C:ℕ} (T:TwoTable N C N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (TwoSampleRowSource.marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    ∃ n≤price N C tab.length,Ticks (TM2.step machine) n (input tab N C) (output tab N C M req):=by
  intro tab M req
  obtain ⟨n,hn,hD⟩:=TwoRankDenseTable.encoded_source T
  obtain ⟨m,hm,hReq⟩:=DirectRequestLoop.encoded_source T
  let zero:=List.replicate N false
  let count:=List.replicate C false
  have h1:=dense_run tab zero count M n hD
  have h2:=ones_run tab zero count M
  have h3:=copy_run tab zero count M (List.replicate N true)
  have h4:=seed_run tab zero count M (List.replicate N true)
  have h5:=req_run tab zero count M req N C m hReq
  have h6:TM2.step machine (cfg (some .done) tab zero count M (List.replicate N true) [] req)=some (output tab N C M req):=rfl
  simp only [zero,count,List.length_replicate] at h1 h2 h3 h4 h5 h6
  refine ⟨n+(2*N+5)+(2*C+3)+1+m+1,?_,?_⟩
  · dsimp [price,tab];omega
  · exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) (ticks_one h6)
end SharpSparseBases.Algorithm.Binary.TwoOriginalFront
