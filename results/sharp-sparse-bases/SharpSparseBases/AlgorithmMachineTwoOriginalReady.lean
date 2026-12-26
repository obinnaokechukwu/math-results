module
public import SharpSparseBases.AlgorithmMachineTwoFeedbackStatic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoOriginalReady
open Turing StackLinker ConditionalTM2 CountedStackCompiler
open SharpSparseBases.Algorithm TwoSampleRowSource
inductive Bank | setup (k:TwoOriginalSetup.Bank) | feedback (k:TwoFeedbackStatic.Bank)
deriving DecidableEq,Fintype
inductive Phase | setup (q:TwoOriginalSetup.Phase) | feedback (q:TwoFeedbackStatic.Phase) | done
deriving Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def NKey:Bank:=.setup (.data (.front TwoOriginalFront.zeroN))
def CKey:Bank:=.setup (.data (.front .r))
def xKey:Bank:=.setup (.seed .x)
def widthKey:Bank:=.setup (.seed .width)
def setupLayout:Layout TwoOriginalSetup.Alphabet Alphabet:=⟨⟨Bank.setup,fun _ _ h=>Bank.setup.inj h⟩,fun _=>Equiv.refl Bool⟩
def feedbackSlot:TwoFeedbackStatic.Bank→Bank | .N=>NKey | .width=>widthKey | k=>.feedback k
def feedbackBack:Bank→TwoFeedbackStatic.Bank
 | .setup (.data (.front (.dense (.row .zero))))=>.N
 | .setup (.seed .width)=>.width
 | .feedback k=>k
 | _=>.saved
theorem feedback_left:Function.LeftInverse feedbackBack feedbackSlot:=by intro k;cases k <;> rfl
def feedbackLayout:Layout TwoFeedbackStatic.Alphabet Alphabet:=⟨⟨feedbackSlot,feedback_left.injective⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .setup q=>relocate setupLayout .setup (fun _=>.feedback (.template 0 .init)) (TwoOriginalSetup.machine q)
 | .feedback q=>relocate feedbackLayout .feedback (fun _=>.done) (TwoFeedbackStatic.machine q)
 | .done=>.halt
def owners (s:TwoOriginalSetup.Bank→List Bool) (f:TwoFeedbackStatic.Bank→List Bool):Bank→List Bool
 | .setup k=>s k
 | .feedback k=>if k=.N ∨ k=.width then [] else f k
def input (tab:List Bool) (N C x:ℕ):Cfg:=⟨some (.setup (.data (.front (.dense (.packet .next))))),none,
  owners (TwoOriginalSetup.input tab N C x).stk (fun _=>[])⟩
def width (N C:ℕ):ℕ:=2*(2*N+C+2)+1
def output (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool):Cfg:=⟨none,none,
  owners (TwoOriginalSetup.output tab N C x M req M' I).stk (TwoFeedbackStatic.output N (width N C)).stk⟩
theorem calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | setup q=>rw [machine,relocate_calls];exact TwoOriginalSetup.calls q
  | feedback q=>rw [machine,relocate_calls];exact (TwoFeedbackStatic.calls q).trans (by decide)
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
theorem setup_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoOriginalSetup.machine) n (TwoOriginalSetup.input tab N C x) (TwoOriginalSetup.output tab N C x M req M' I)):
    Ticks (TM2.step machine) n (input tab N C x)
      ⟨some (.feedback (.template 0 .init)),none,owners (TwoOriginalSetup.output tab N C x M req M' I).stk (fun _=>[])⟩:=by
  apply stage setupLayout Phase.setup (.feedback (.template 0 .init)) TwoOriginalSetup.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (((TwoOriginalSetup.input tab N C x).stk k).map id)=_;simp
  · funext k;change (((TwoOriginalSetup.output tab N C x M req M' I).stk k).map id)=_;simp [TwoOriginalSetup.output]
  · intro j hj;cases j with | setup k=>exact False.elim (hj k rfl) | _=>rfl
theorem feedback_project (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (s:TwoFeedbackStatic.Bank→List Bool)
    (hN:s .N=List.replicate N false) (hw:s .width=List.replicate (width N C) false):
    project feedbackLayout (owners (TwoOriginalSetup.output tab N C x M req M' I).stk s)=s:=by
  funext k
  change (owners (TwoOriginalSetup.output tab N C x M req M' I).stk s (feedbackSlot k)).map id=_
  rw [List.map_id]
  cases k <;> first | rfl | exact hN.symm | exact hw.symm
theorem feedback_run (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoFeedbackStatic.machine) n (TwoFeedbackStatic.input N (width N C)) (TwoFeedbackStatic.output N (width N C))):
    Ticks (TM2.step machine) n
      ⟨some (.feedback (.template 0 .init)),none,owners (TwoOriginalSetup.output tab N C x M req M' I).stk (fun _=>[])⟩
      ⟨some .done,none,(output tab N C x M req M' I).stk⟩:=by
  apply stage feedbackLayout Phase.feedback .done TwoFeedbackStatic.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    have he:owners (TwoOriginalSetup.output tab N C x M req M' I).stk (fun _=>[])=
        owners (TwoOriginalSetup.output tab N C x M req M' I).stk (TwoFeedbackStatic.initial N (width N C)):=by
      funext k;cases k with | setup j=>rfl | feedback j=>cases j <;> rfl
    rw [he]
    exact feedback_project tab N C x M req M' I _ rfl rfl
  · exact feedback_project tab N C x M req M' I _ rfl rfl
  · intro j hj;cases j with
    | feedback k=>by_cases e:k=.N ∨ k=.width
                  · rcases e with rfl|rfl <;> rfl
                  · exact False.elim (hj k (by cases k <;> simp_all [feedbackLayout,feedbackSlot]))
    | _=>rfl
def price (N C x L:ℕ):ℕ:=TwoOriginalSetup.price N C x L+TwoFeedbackStatic.price N (width N C)+1
theorem encoded_source {N C:ℕ} (T:TwoTable N C N) (x:Fin N):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ n≤price N C x.val tab.length,Ticks (TM2.step machine) n (input tab N C x.val) (output tab N C x.val M req M' I):=by
  intro tab M req M' I
  obtain ⟨n,hn,h1⟩:=TwoOriginalSetup.encoded_source T x
  obtain ⟨m,hm,h2⟩:=TwoFeedbackStatic.encoded N (width N C) (by unfold width;omega)
  have h3:=setup_run tab N C x.val M req M' I n h1
  have h4:=feedback_run tab N C x.val M req M' I m h2
  have h5:TM2.step machine ⟨some .done,none,(output tab N C x.val M req M' I).stk⟩=some (output tab N C x.val M req M' I):=rfl
  refine ⟨n+m+1,?_,ticks_join (ticks_join h3 h4) (ticks_one h5)⟩
  dsimp [price,tab];omega
noncomputable section
open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
instance :Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 6 hL calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def inputP (p:ℕ):ℕ:=TwoOriginalSetup.inputP p
def clockP (p:ℕ):ℕ:=TwoOriginalSetup.clockP p+TwoFeedbackStatic.price (width p p) (width p p)+1
theorem price_bound {N C x L p:ℕ} (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:L≤DirectRequestLoop.tableSize p):
    price N C x L≤clockP p:=by
  have h1:=TwoOriginalSetup.price_mono hN hC hx hL
  have h2:=TwoFeedbackStatic.price_bound N (width N C) (width p p) (by unfold width;omega) (by unfold width;omega)
  unfold price clockP
  omega
theorem input_bound (tab:List Bool) (N C x p:ℕ) (hN:N≤p) (hC:C≤p) (hx:x≤p) (hL:tab.length≤DirectRequestLoop.tableSize p):
    Bounded (input tab N C x).stk (inputP p):=by
  have h:=TwoOriginalSetup.input_bound tab N C x p hN hC hx hL
  intro k;cases k with
  | setup j=>exact h j
  | feedback j=>simp [input,owners]
theorem encoded_source_one_tape {N C:ℕ} (T:TwoTable N C N) (x:Fin N) (p:ℕ) (hN:N≤p) (hC:C≤p):
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    let M:=DenseRowRead.markedDense (available T) (marks T)
    let req:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder PivotAttemptCycle.twoOrder) (PivotAttemptCycle.directIncidence T))
    let M':=DenseRowRead.markedDense (available (relabelTwo T Finset.univ)) (marks (relabelTwo T Finset.univ))
    let I:=DenseRowRead.dense (available T)
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (inputP p) (clockP p),
      TrCfg (output tab N C x.val M req M' I) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputP p) (input tab N C x.val)) z:=by
  intro tab M req M' I
  obtain ⟨n,hn,h⟩:=encoded_source T x
  have hL:=DirectRequestLoop.table_bound T p hN hC hN
  exact ordinary_run _ _ n _ _ h (hn.trans (price_bound hN hC (x.isLt.le.trans hN) hL))
    (input_bound tab N C x.val p hN hC (x.isLt.le.trans hN) hL)
end
end SharpSparseBases.Algorithm.Binary.TwoOriginalReady
