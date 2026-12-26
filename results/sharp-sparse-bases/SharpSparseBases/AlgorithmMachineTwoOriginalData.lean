module
public import SharpSparseBases.AlgorithmMachineTwoOriginalFront
public import SharpSparseBases.AlgorithmMachineTwoFixedRowTrials
public import SharpSparseBases.AlgorithmMachineTwoResidualPrepare
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalData
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | front (k:TwoOriginalFront.Bank) | res (k:TwoResidualPrepare.Bank) | work
deriving DecidableEq,Fintype
inductive Phase | front (q:TwoOriginalFront.Phase) | ones (q:TwoTemplateBits.Phase) | res (q:TwoResidualPrepare.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def frontLayout:Layout TwoOriginalFront.Alphabet Alphabet:=⟨⟨Bank.front,fun _ _ h=>Bank.front.inj h⟩,fun _=>Equiv.refl Bool⟩
def resSlot :TwoResidualPrepare.Bank→Bank
 | .originalM=>.front TwoOriginalFront.marks
 | .dim=>.front TwoOriginalFront.zeroN
 | k=>.res k
def resBack :Bank→TwoResidualPrepare.Bank
 | .front (.dense .dense)=>.originalM
 | .front (.dense (.row .zero))=>.dim
 | .res k=>k
 | _=>.work
theorem res_left:Function.LeftInverse resBack resSlot:=by intro k;cases k <;> rfl
def resLayout:Layout TwoResidualPrepare.Alphabet Alphabet:=⟨⟨resSlot,res_left.injective⟩,fun _=>Equiv.refl Bool⟩
def onesSlot:TwoTemplateBits.Bank→Bank | .source=>.front .r | .saved=>.work | .out=>.res TwoResidualPrepare.residual
def onesLayout:Layout TwoTemplateBits.Alphabet Alphabet:=⟨⟨onesSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .front q=>relocate frontLayout .front (fun _=>.ones .init) (TwoOriginalFront.machine q)
 | .ones q=>relocate onesLayout .ones (fun _=>.res (.copy .rows .take)) (TwoTemplateBits.machine .ones q)
 | .res q=>relocate resLayout .res (fun _=>.done) (TwoResidualPrepare.machine q)
 | .done=>.halt
def owners (f:TwoOriginalFront.Bank→List Bool) (s:TwoResidualPrepare.Bank→List Bool):Bank→List Bool
 | .front k=>f k
 | .res k=>if k=.originalM ∨ k=.dim then [] else s k
 | .work=>[]
def input (tab:List Bool) (N C:ℕ):Cfg:=⟨some (.front (.dense (.packet .next))),none,owners (TwoOriginalFront.input tab N C).stk (fun _=>[])⟩
def output (tab:List Bool) (N C:ℕ) (M req M' I:List Bool):Cfg:=
  ⟨none,none,owners (TwoOriginalFront.output tab N C M req).stk
    (TwoResidualPrepare.output N C M (List.replicate C true) M' I).stk⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | front q=>rw [machine,relocate_calls];exact (TwoOriginalFront.calls q).trans (by decide)
  | ones q=>rw [machine,relocate_calls];exact (TwoTemplateBits.stack_calls .ones q).trans (by decide)
  | res q=>rw [machine,relocate_calls];exact TwoResidualPrepare.stack_calls q
  | done=>decide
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
theorem front_run (tab:List Bool) (N C:ℕ) (M req:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoOriginalFront.machine) n (TwoOriginalFront.input tab N C) (TwoOriginalFront.output tab N C M req)):
    Ticks (TM2.step machine) n (input tab N C)
      ⟨some (.ones .init),none,owners (TwoOriginalFront.output tab N C M req).stk (fun _=>[])⟩:=by
  apply stage frontLayout Phase.front (.ones .init) TwoOriginalFront.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (((TwoOriginalFront.input tab N C).stk k).map id)=_;simp
  · funext k;change (((TwoOriginalFront.output tab N C M req).stk k).map id)=_;simp [TwoOriginalFront.output,TwoOriginalFront.cfg]
  · intro j hj;cases j with | front k=>exact False.elim (hj k rfl) | _=>rfl
set_option linter.unusedSimpArgs false in
theorem ones_run (tab:List Bool) (N C:ℕ) (M req:List Bool):
    Ticks (TM2.step machine) (2*C+5)
      ⟨some (.ones .init),none,owners (TwoOriginalFront.output tab N C M req).stk (fun _=>[])⟩
      ⟨some (.res (.copy .rows .take)),none,owners (TwoOriginalFront.output tab N C M req).stk
        (TwoResidualPrepare.input N M (List.replicate C true)).stk⟩:=by
  have h:=TwoTemplateBits.repeat_run .ones (Or.inr rfl) (List.replicate C false) [] none
  simp only [List.length_replicate,List.append_nil,decide_true] at h
  apply stage onesLayout Phase.ones (.res (.copy .rows .take)) (TwoTemplateBits.machine .ones) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,onesLayout,onesSlot,owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,TwoOriginalFront.output,TwoOriginalFront.cfg,TwoOriginalFront.owners]
  · funext k;cases k <;> simp [project,onesLayout,onesSlot,owners,TwoTemplateBits.owners,TwoOriginalFront.output,TwoOriginalFront.cfg,TwoOriginalFront.owners,TwoResidualPrepare.input,TwoResidualPrepare.cfg,TwoResidualPrepare.owners,TwoResidualPrepare.residual,TwoResidualMatrix.owners]
  · intro j hj
    cases j with
    | res k=>cases k with
      | matrix k=>cases k with
        | maskOrig=>exact False.elim (hj .out rfl)
        | child k=>cases k with
          | child k=>cases k <;> rfl
          | _=>rfl
        | _=>rfl
      | count k=>cases k <;> rfl
      | _=>rfl
    | _=>rfl
theorem res_project (tab:List Bool) (N C:ℕ) (M req:List Bool) (s:TwoResidualPrepare.Bank→List Bool)
    (hM:s .originalM=M) (hN:s .dim=List.replicate N false):
    project resLayout (owners (TwoOriginalFront.output tab N C M req).stk s)=s:=by
  funext k
  change (owners (TwoOriginalFront.output tab N C M req).stk s (resSlot k)).map id=_
  rw [List.map_id]
  cases k <;> first | rfl | exact hM.symm | exact hN.symm
theorem res_run (tab:List Bool) (N C:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoResidualPrepare.machine) n (TwoResidualPrepare.input N M (List.replicate C true))
      (TwoResidualPrepare.output N C M (List.replicate C true) M' I)):
    Ticks (TM2.step machine) n
      ⟨some (.res (.copy .rows .take)),none,owners (TwoOriginalFront.output tab N C M req).stk
        (TwoResidualPrepare.input N M (List.replicate C true)).stk⟩
      ⟨some .done,none,(output tab N C M req M' I).stk⟩:=by
  apply stage resLayout Phase.res .done TwoResidualPrepare.machine (fun _=>rfl) h
  · exact ⟨rfl,rfl,res_project tab N C M req _ rfl rfl⟩
  · exact res_project tab N C M req _ rfl rfl
  · intro j hj;cases j with
    | res k=>by_cases e:k=.originalM ∨ k=.dim
             · rcases e with rfl|rfl <;> rfl
             · exact False.elim (hj k (by cases k <;> simp_all [resLayout,resSlot]))
    | _=>rfl
open SharpSparseBases.Algorithm TwoSampleRowSource
theorem available_full {N C:ℕ} (T:TwoTable N C N):
    available (relabelTwo T (Finset.univ:Finset (Fin C)))=available T:=by
  funext x
  have h:=TwoFixedRowTrials.finish_mask T x Finset.univ
  rw [show (TwoFixedRowTrials.rowRanks (relabelTwo T Finset.univ) x).toFinset=available (relabelTwo T Finset.univ) x by
      exact TwoSampleRowSource.selected_mask _] at h
  exact h
def price (N C L:ℕ):ℕ:=TwoOriginalFront.price N C L+2*C+5+TwoResidualPrepare.price N C+1
theorem encoded_source {N C:ℕ} (T:TwoTable N C N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ n≤price N C tab.length,Ticks (TM2.step machine) n (input tab N C) (output tab N C M req M' I):=by
  intro tab M req M' I
  obtain ⟨n,hn,h1⟩:=TwoOriginalFront.encoded_source T
  obtain ⟨m,hm,h2⟩:=TwoResidualPrepare.encoded_source T Finset.univ
  have hM:Bitmap.mask (Finset.univ:Finset (Fin C))=List.replicate C true:=by simp [Bitmap.mask,List.ofFn_const]
  change Ticks (TM2.step TwoResidualPrepare.machine) m (TwoResidualPrepare.input N M (Bitmap.mask (Finset.univ:Finset (Fin C))))
    (TwoResidualPrepare.output N (Finset.univ:Finset (Fin C)).card M (Bitmap.mask (Finset.univ:Finset (Fin C))) M'
       (DenseRowRead.dense (available (relabelTwo T Finset.univ)))) at h2
  rw [hM] at h2
  have hC:(Finset.univ:Finset (Fin C)).card=C:=by simp
  have he:=congrArg (fun c=>TwoResidualPrepare.output N c M (List.replicate C true) M'
    (DenseRowRead.dense (available (relabelTwo T Finset.univ)))) hC
  rw [he,available_full T] at h2
  have h3:=front_run tab N C M req n h1
  have h4:=ones_run tab N C M req
  have h5:=res_run tab N C M req M' I m h2
  have h6:TM2.step machine ⟨some .done,none,(output tab N C M req M' I).stk⟩=some (output tab N C M req M' I):=rfl
  refine ⟨n+(2*C+5)+m+1,?_,?_⟩
  · dsimp [price,tab];omega
  · exact ticks_join (ticks_join (ticks_join h3 h4) h5) (ticks_one h6)
end SharpSparseBases.Algorithm.Binary.TwoOriginalData
