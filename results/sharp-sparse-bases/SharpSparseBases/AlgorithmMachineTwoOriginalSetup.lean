module
public import SharpSparseBases.AlgorithmMachineTwoDirectSeed
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalSetup
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | data (k:TwoOriginalData.Bank) | seed (k:TwoDirectSeed.Bank)
deriving DecidableEq,Fintype
inductive Phase | data (q:TwoOriginalData.Phase) | seed (q:TwoDirectSeed.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def dataLayout:Layout TwoOriginalData.Alphabet Alphabet:=⟨⟨Bank.data,fun _ _ h=>Bank.data.inj h⟩,fun _=>Equiv.refl Bool⟩
def seedSlot:TwoDirectSeed.Bank→Bank
 | .N=>.data (.front TwoOriginalFront.zeroN)
 | .C=>.data (.front .r)
 | k=>.seed k
def seedBack:Bank→TwoDirectSeed.Bank
 | .data (.front (.dense (.row .zero)))=>.N
 | .data (.front .r)=>.C
 | .seed k=>k
 | _=>.work
theorem seed_left:Function.LeftInverse seedBack seedSlot:=by intro k;cases k <;> rfl
def seedLayout:Layout TwoDirectSeed.Alphabet Alphabet:=⟨⟨seedSlot,seed_left.injective⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .data q=>relocate dataLayout .data (fun _=>.seed (.copy 0 .take)) (TwoOriginalData.machine q)
 | .seed q=>relocate seedLayout .seed (fun _=>.done) (TwoDirectSeed.machine q)
 | .done=>.halt
def owners (data:TwoOriginalData.Bank→List Bool) (seed:TwoDirectSeed.Bank→List Bool):Bank→List Bool
 | .data k=>data k
 | .seed k=>if k=.N ∨ k=.C then [] else seed k
def input (tab:List Bool) (N C x:ℕ):Cfg:=⟨some (.data (.front (.dense (.packet .next)))),none,
  owners (TwoOriginalData.input tab N C).stk (TwoDirectSeed.initial N C x)⟩
def output (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool):Cfg:=
  ⟨none,none,owners (TwoOriginalData.output tab N C M req M' I).stk (TwoDirectSeed.finalWords N C x)⟩
theorem calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | data q=>rw [machine,relocate_calls];exact (TwoOriginalData.calls q).trans (by decide)
  | seed q=>rw [machine,relocate_calls];exact TwoDirectSeed.calls q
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
theorem data_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoOriginalData.machine) n (TwoOriginalData.input tab N C) (TwoOriginalData.output tab N C M req M' I)):
    Ticks (TM2.step machine) n (input tab N C x)
      ⟨some (.seed (.copy 0 .take)),none,owners (TwoOriginalData.output tab N C M req M' I).stk (TwoDirectSeed.initial N C x)⟩:=by
  apply stage dataLayout Phase.data (.seed (.copy 0 .take)) TwoOriginalData.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (((TwoOriginalData.input tab N C).stk k).map id)=_;simp
  · funext k;change (((TwoOriginalData.output tab N C M req M' I).stk k).map id)=_;simp [TwoOriginalData.output]
  · intro j hj;cases j with | data k=>exact False.elim (hj k rfl) | _=>rfl
theorem seed_project (tab:List Bool) (N C:ℕ) (M req M' I:List Bool) (s:TwoDirectSeed.Bank→List Bool)
    (hN:s .N=List.replicate N false) (hC:s .C=List.replicate C false):
    project seedLayout (owners (TwoOriginalData.output tab N C M req M' I).stk s)=s:=by
  funext k
  change (owners (TwoOriginalData.output tab N C M req M' I).stk s (seedSlot k)).map id=_
  rw [List.map_id]
  cases k <;> first | rfl | exact hN.symm | exact hC.symm
theorem seed_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoDirectSeed.machine) n (TwoDirectSeed.input N C x) (TwoDirectSeed.output N C x)):
    Ticks (TM2.step machine) n
      ⟨some (.seed (.copy 0 .take)),none,owners (TwoOriginalData.output tab N C M req M' I).stk (TwoDirectSeed.initial N C x)⟩
      ⟨some .done,none,(output tab N C x M req M' I).stk⟩:=by
  apply stage seedLayout Phase.seed .done TwoDirectSeed.machine (fun _=>rfl) h
  · exact ⟨rfl,rfl,seed_project tab N C M req M' I _ rfl rfl⟩
  · exact seed_project tab N C M req M' I _ rfl rfl
  · intro j hj;cases j with
    | seed k=>by_cases e:k=.N ∨ k=.C
              · rcases e with rfl|rfl <;> rfl
              · exact False.elim (hj k (by cases k <;> simp_all [seedLayout,seedSlot]))
    | _=>rfl
open SharpSparseBases.Algorithm TwoSampleRowSource
def price (N C x L:ℕ):ℕ:=TwoOriginalData.price N C L+TwoDirectSeed.price N C x+1
theorem encoded_source {N C:ℕ} (T:TwoTable N C N) (x:Fin N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ n≤price N C x.val tab.length,Ticks (TM2.step machine) n (input tab N C x.val) (output tab N C x.val M req M' I):=by
  intro tab M req M' I
  obtain ⟨n,hn,h1⟩:=TwoOriginalData.encoded_source T
  obtain ⟨m,hm,h2⟩:=TwoDirectSeed.encoded N C x.val x.isLt
  have h3:=data_run tab N C x.val M req M' I n h1
  have h4:=seed_run tab N C x.val M req M' I m h2
  have h5:TM2.step machine ⟨some .done,none,(output tab N C x.val M req M' I).stk⟩=some (output tab N C x.val M req M' I):=rfl
  refine ⟨n+m+1,?_,ticks_join (ticks_join h3 h4) (ticks_one h5)⟩
  dsimp [price,tab];omega
end SharpSparseBases.Algorithm.Binary.TwoOriginalSetup
