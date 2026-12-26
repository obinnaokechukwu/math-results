module
public import SharpSparseBases.AlgorithmMachinePivotTargetContribution
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic
/-! Actual repeated target coverage accumulator. Shared queue/weights/U
remain in child owners; each visit copies the literal width-matched one
seed, executes the actual child, physically transfers the output to the
accumulator and increments the target index. The loop consumes exactly
one raw target token per visit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCoverageLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | child (b:PivotTargetContribution.Bank) | seed | remaining | saved | rev | temp
deriving DecidableEq, Repr, Fintype
inductive Phase | next | seed (p:CopyWord.Phase) | child (p:PivotTargetContribution.Phase) | move (b:Bool) (p:ReverseMove.Phase) | incr | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def seedSlot:PivotTargetContribution.Bank:=.miss (.miss (.prod (.inl .multiplier)))
def indexSlot:PivotTargetContribution.Bank:=.miss PivotTargetContribution.indexSlot
def totalSlot:PivotTargetContribution.Bank:=.cover (.step .total)
def outputSlot:PivotTargetContribution.Bank:=.cover (.step (.add .output))
def copySlot:CopyWord.Bank→Bank | .source=>.seed | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.child seedSlot
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def childLayout:Layout PivotTargetContribution.Alphabet Alphabet:=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot (b:Bool):ReverseMove.Bank→Bank
  | .word=>if b then .temp else .child outputSlot
  | .out=>if b then .child totalSlot else .temp
def moveLayout (b:Bool):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot b,by intro a c h;cases b <;> cases a <;> cases c <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop .remaining (fun _ b=>b) (.branch Option.isSome
      (.load (fun _=>none) (.goto fun _=>.seed (.read false))) (.goto fun _=>.done))
  | .seed p=>relocate copyLayout Phase.seed (fun _=>.child (.miss (.copy (.read false)))) (CopyWord.machine p)
  | .child p=>relocate childLayout Phase.child (fun _=>.move false .move) (PivotTargetContribution.machine p)
  | .move b p=>relocate (moveLayout b) (Phase.move b) (fun _=>if b then .incr else .move true .move) (ReverseMove.machine p)
  | .incr=>.push (.child indexSlot) (fun _=>false) (.goto fun _=>.next)
  | .done=>.halt
def owners (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (remaining:ℕ) (temp:List Bool):Bank→List Bool
  | .child b=>c b | .seed=>seed | .remaining=>List.replicate remaining true | .temp=>temp | _=>[]
def cfg (q:Option Phase) (v:Register) (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (remaining:ℕ) (temp:List Bool):Cfg:=
  ⟨q,v,owners c seed remaining temp⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | seed p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | child p=>rw [machine,relocate_calls];exact PivotTargetContribution.stack_calls p
  | move b p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

set_option linter.unusedSimpArgs false in
theorem nextStep (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n:ℕ) (v:Register):
    TM2.step machine (cfg (some .next) v c seed (n+1) [])=
      some (cfg (some (.seed (.read false))) none c seed n []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
theorem seedRun (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n:ℕ) (hc:c seedSlot=[]):
    Ticks (TM2.step machine) (3*seed.length+4)
      (cfg (some (.seed (.read false))) none c seed n [])
      (cfg (some (.child (.miss (.copy (.read false))))) none (Function.update c seedSlot seed) seed n []):=by
  apply liftExact copyLayout Phase.seed (fun _=>.child (.miss (.copy (.read false)))) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy seed none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> first | rfl | exact hc
  · funext b;change List.map id _=_;rw [List.map_id]
    cases b <;> rfl
  · intro j hj;cases j with
    | child b=>by_cases hb:b=seedSlot
               · subst b;exact (hj .forwardCopy rfl).elim
               · exact Function.update_of_ne hb _ _
    | _=>rfl

theorem childRun (start finish:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n t:ℕ) (v:Register)
    (h:Ticks (TM2.step PivotTargetContribution.machine) t ⟨some (.miss (.copy (.read false))),none,start⟩ ⟨none,v,finish⟩):
    Ticks (TM2.step machine) t (cfg (some (.child (.miss (.copy (.read false))))) none start seed n [])
      (cfg (some (.move false .move)) v finish seed n []):=by
  apply liftExact childLayout Phase.child (fun _=>.move false .move) PivotTargetContribution.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | child b=>exact (hj b rfl).elim | _=>rfl

theorem moveRun (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n:ℕ) (v:Register) (h:c totalSlot=[]):
    let word:=c outputSlot
    Ticks (TM2.step machine) (2*word.length+4)
      (cfg (some (.move false .move)) v c seed n [])
      (cfg (some .incr) none (Function.update (Function.update c outputSlot []) totalSlot word) seed n []):=by
  intro word
  let c':=Function.update c outputSlot []
  have h1:Ticks (TM2.step machine) (word.length+2)
    (cfg (some (.move false .move)) v c seed n [])
    (cfg (some (.move true .move)) none c' seed n word.reverse):=by
    apply liftExact (moveLayout false) (Phase.move false) (fun _=>.move true .move) ReverseMove.machine (fun _=>rfl) (ReverseMove.encoded word [] v)
    · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
    · funext b;change List.map id _=_;rw [List.map_id]
      cases b <;> simp [c',moveLayout,moveSlot,owners,ReverseMove.owners]
    · intro j hj;cases j with
      | child b=>
        by_cases hb:b=outputSlot
        · subst b;exact (hj .word rfl).elim
        · exact Function.update_of_ne hb _ _
      | temp=>exact (hj .out rfl).elim
      | _=>rfl
  have hTotal:c' totalSlot=[]:=by unfold c';rw [Function.update_of_ne (by decide : totalSlot≠outputSlot)];exact h
  have h2:Ticks (TM2.step machine) (word.reverse.length+2)
    (cfg (some (.move true .move)) none c' seed n word.reverse)
    (cfg (some .incr) none (Function.update c' totalSlot word) seed n []):=by
    have H:=ReverseMove.encoded word.reverse [] none
    simp only [List.reverse_reverse,List.append_nil] at H
    apply liftExact (moveLayout true) (Phase.move true) (fun _=>.incr) ReverseMove.machine (fun _=>rfl) H
    · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> first | rfl | exact hTotal
    · funext b;change List.map id _=_;rw [List.map_id]
      cases b <;> simp [moveLayout,moveSlot,owners,ReverseMove.owners]
    · intro j hj;cases j with
      | child b=>
        by_cases hb:b=totalSlot
        · subst b;exact (hj .out rfl).elim
        · exact Function.update_of_ne hb _ _
      | temp=>exact (hj .word rfl).elim
      | _=>rfl
  simpa [List.length_reverse,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem incrStep (c:PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n:ℕ):
    TM2.step machine (cfg (some .incr) none c seed n [])=
      some (cfg (some .next) none (Function.update c indexSlot (false::c indexSlot)) seed n []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext b
  cases b with
  | child b=>by_cases h:b=indexSlot <;> simp [h,owners,Function.update]
  | _=>rfl

theorem oneStage (c c':PivotTargetContribution.Bank→List Bool) (seed:List Bool) (n t:ℕ) (v:Register)
    (hs:c seedSlot=[]) (ht:c' totalSlot=[])
    (h:Ticks (TM2.step PivotTargetContribution.machine) t ⟨some (.miss (.copy (.read false))),none,Function.update c seedSlot seed⟩ ⟨none,v,c'⟩):
    let sum:=c' outputSlot
    let d:=Function.update (Function.update c' outputSlot []) totalSlot sum
    Ticks (TM2.step machine) (1+(3*seed.length+4)+t+(2*sum.length+4)+1)
      (cfg (some .next) none c seed (n+1) [])
      (cfg (some .next) none (Function.update d indexSlot (false::d indexSlot)) seed n []):=by
  intro sum d
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_one (nextStep c seed n none))
    (seedRun c seed n hs)) (childRun (Function.update c seedSlot seed) c' seed n t v h))
    (moveRun c' seed n v ht)) (ticks_one (incrStep d seed n))

end SharpSparseBases.Algorithm.Binary.PivotCoverageLoop

namespace SharpSparseBases.Algorithm.Binary.PivotCoverageLoop
open Turing ConditionalTM2
open scoped BigOperators

def contribution {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s:ℕ) (a:Fin C):ℕ:=
  if a∈U then s^ms.length else s^ms.length-PivotInteger.missNum s ms a
def partialSum {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s j:ℕ):ℕ:=
  ∑ a∈Finset.univ.filter (fun a:Fin C=>a.val<j),contribution ms U s a
theorem prefix_step {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s j:ℕ) (hj:j<C):
    partialSum ms U s (j+1)=partialSum ms U s j+contribution ms U s ⟨j,hj⟩:=by
  unfold partialSum
  have H:(Finset.univ.filter (fun a:Fin C=>a.val<j+1))=
      insert ⟨j,hj⟩ (Finset.univ.filter (fun a:Fin C=>a.val<j)):=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    have he:a=(⟨j,hj⟩:Fin C)↔a.val=j:=Fin.ext_iff
    rw [he];omega
  rw [H,Finset.sum_insert (by simp)]
  omega
theorem prefix_le {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s j:ℕ):
    partialSum ms U s j≤C*s^ms.length:=by
  unfold partialSum
  calc _≤∑ _a∈Finset.univ.filter (fun a:Fin C=>a.val<j),s^ms.length:=Finset.sum_le_sum fun i _=>by unfold contribution;split <;> omega
       _≤∑ _a:Fin C,s^ms.length:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
       _=_:=by simp

def sourceOwner {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ)
    (seed total result:List Bool):PivotTargetContribution.Bank→List Bool:=
  PivotTargetContribution.owners
    (PivotTargetMiss.owners (TrialList.queueWire (ms.map Bitmap.mask)) [] (RowLookup.tokens j) (PivotMissEval.rawWords w s) [] seed [])
    (PivotCoverageChoose.owners (Bitmap.mask U) (RowLookup.tokens j) (bits w 0) (bits w (s^ms.length)) [] [] [] [] [] total result)

theorem source_seed_blank {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ) (total result:List Bool):
    sourceOwner ms U w s j [] total result seedSlot=[]:=rfl
theorem source_seed_update {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ) (total result seed:List Bool):
    Function.update (sourceOwner ms U w s j [] total result) seedSlot seed=
      sourceOwner ms U w s j seed total result:=by
  funext k
  cases k with
  | miss b=>cases b with
    | miss b=>cases b with
      | prod b=>cases b with
        | inl b=>cases b <;> rfl
        | inr b=>cases b <;> rfl
      | wire b=>cases b <;> rfl
    | target b=>cases b <;> rfl
    | _=>rfl
  | cover b=>cases b <;> rfl

theorem source_retire {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ) (result:List Bool):
    let c:=sourceOwner ms U w s j [] [] result
    let d:=Function.update (Function.update c outputSlot []) totalSlot (c outputSlot)
    Function.update d indexSlot (false::d indexSlot)=sourceOwner ms U w s (j+1) [] result []:=by
  intro c d
  funext k
  cases k with
  | miss b=>cases b with
    | target b=>cases b <;> rfl
    | miss b=>cases b with
      | prod b=>cases b with
        | inl b=>cases b <;> rfl
        | inr b=>cases b <;> rfl
      | wire b=>cases b <;> rfl
    | _=>rfl
  | cover b=>cases b with
    | step b=>cases b with
      | sub b=>cases b <;> rfl
      | add b=>cases b <;> rfl
      | _=>rfl
    | read b=>cases b <;> rfl
    | _=>rfl

theorem record_length (word:List Bool): (MultiplierWordEmit.record word).length=2*word.length+2:=by
  have H (l:List Bool):(CoeffLoad.bitField l).length=2*l.length+1:=by
    induction l with
    | nil=>rfl
    | cons x l ih=>simp [CoeffLoad.bitField,ih];omega
  simp [MultiplierWordEmit.record,H]
theorem records_length (w s:ℕ) (flags:List Bool):
    (PivotFactorWire.records (PivotMissEval.rawWords w s) flags).length=flags.length*(2*w+2):=by
  induction flags with
  | nil=>simp [PivotFactorWire.records]
  | cons b fs ih=>
    simp [PivotFactorWire.records,List.flatMap_cons,List.length_append,record_length,PivotMissEval.rawWords,bits_length] at *
    rw [Nat.add_mul,one_mul]
    omega

def stagePrice (C n queue w:ℕ):ℕ:=
  3*queue+4+n*(5*C+5*C+21)+3+
    (n*(2*w+4)+1+n*(2*w+2)+3+n*(20*w^2+21*w+9)+w+4)+1+
    (5*C+27*w+40)+1+1+(3*w+4)+(2*w+4)+1

theorem source_stage {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ) (hj:j<C)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w) (hfull:C*s^ms.length<2^w):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    ∃n≤stagePrice C ms.length queue.length w,Ticks (TM2.step machine) n
      (cfg (some .next) none (sourceOwner ms U w s j [] (bits w (partialSum ms U s j)) []) (bits w 1).reverse (C-j) [])
      (cfg (some .next) none (sourceOwner ms U w s (j+1) [] (bits w (partialSum ms U s (j+1))) []) (bits w 1).reverse (C-(j+1)) []):=by
  intro queue
  let a:Fin C:=⟨j,hj⟩
  let q:=partialSum ms U s j
  let q':=partialSum ms U s (j+1)
  let c:=sourceOwner ms U w s j [] (bits w q) []
  let c':=sourceOwner ms U w s j [] [] (bits w q')
  have he:q'=q+contribution ms U s a:=prefix_step ms U s j hj
  have hf:q'<2^w:=(prefix_le ms U s (j+1)).trans_lt hfull
  have hq:q+(if a∈U then s^ms.length else s^ms.length-PivotInteger.missNum s ms a)<2^w:=by change q+contribution ms U s a<2^w;rw [←he];exact hf
  obtain ⟨n,hn,v,h⟩:=PivotTargetContribution.encoded_source_contribution ms U a w s q hs h1 hcap hpow hq
  have hstart:Function.update c seedSlot (bits w 1).reverse=sourceOwner ms U w s j (bits w 1).reverse (bits w q) []:=source_seed_update _ _ _ _ _ _ _ _
  have H:Ticks (TM2.step PivotTargetContribution.machine) n ⟨some (.miss (.copy (.read false))),none,Function.update c seedSlot (bits w 1).reverse⟩ ⟨none,v,c'⟩:=by
    rw [hstart]
    dsimp only [c']
    rw [he]
    have hI:sourceOwner ms U w s j (bits w 1).reverse (bits w q) []=
      PivotTargetContribution.owners
        (PivotTargetMiss.owners queue [] (RowLookup.tokens j) (PivotMissEval.rawWords w s) [] (bits w 1).reverse [])
        (PivotCoverageChoose.owners (Bitmap.mask U) [] (bits w 0) (bits w (s^ms.length)) [] [] [] [] [] (bits w q) []) :=by
      funext k
      cases k with
      | miss b=>rfl
      | cover b=>cases b <;> rfl
    rw [hI]
    exact h
  have hzero:c' totalSlot=[]:=rfl
  have hseed:c seedSlot=[]:=rfl
  have hstage:=oneStage c c' (bits w 1).reverse (C-(j+1)) n v hseed hzero H
  have hr:C-(j+1)+1=C-j:=by omega
  dsimp only [c'] at hstage
  rw [hr,source_retire ms U w s j (bits w q')] at hstage
  refine ⟨_,?_,hstage⟩
  have hL:(sourceOwner ms U w s j [] [] (bits w q') outputSlot).length=w:=bits_length _ _
  simp only [List.length_reverse,bits_length,hL] at hstage
  unfold stagePrice
  simp only [List.length_reverse,bits_length,hL]
  rw [records_length,List.length_map] at hn
  have hA:a.val≤C:=a.isLt.le
  have hN:=Nat.mul_le_mul_left ms.length (show 5*C+5*a.val+21≤5*C+5*C+21 by omega)
  change _≤_ at hn
  dsimp [queue]
  omega

theorem collect_source {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s j:ℕ) (hj:j≤C)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w) (hfull:C*s^ms.length<2^w):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    ∃n≤(C-j)*stagePrice C ms.length queue.length w,Ticks (TM2.step machine) n
      (cfg (some .next) none (sourceOwner ms U w s j [] (bits w (partialSum ms U s j)) []) (bits w 1).reverse (C-j) [])
      (cfg (some .next) none (sourceOwner ms U w s C [] (bits w (partialSum ms U s C)) []) (bits w 1).reverse 0 []):=by
  intro queue
  by_cases h:j=C
  · subst j
    exact ⟨0,by simp,by simpa using Ticks.nil (cfg (some .next) none (sourceOwner ms U w s C [] (bits w (partialSum ms U s C)) []) (bits w 1).reverse 0 [])⟩
  · have hj':j<C:=by omega
    obtain ⟨n,hn,h1'⟩:=source_stage ms U w s j hj' hs h1 hcap hpow hfull
    obtain ⟨m,hm,h2⟩:=collect_source ms U w s (j+1) (by omega) hs h1 hcap hpow hfull
    refine ⟨n+m,?_,ticks_join h1' h2⟩
    rw [show C-j=(C-(j+1))+1 by omega,Nat.add_mul,one_mul]
    change n≤stagePrice C ms.length queue.length w at hn
    change m≤(C-(j+1))*stagePrice C ms.length queue.length w at hm
    omega
termination_by C-j
decreasing_by omega

theorem prefix_zero {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s:ℕ):partialSum ms U s 0=0:=by simp [partialSum]
theorem prefix_full {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (s:ℕ):
    partialSum ms U s C=PivotInteger.coverageNum s U ms:=by
  simp [partialSum,PivotInteger.coverageNum,contribution]

theorem encoded_coverage {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s:ℕ)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w) (hfull:C*s^ms.length<2^w):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    ∃n≤C*stagePrice C ms.length queue.length w+2,Ticks (TM2.step machine) n
      (cfg (some .next) none (sourceOwner ms U w s 0 [] (bits w 0) []) (bits w 1).reverse C [])
      (cfg none none (sourceOwner ms U w s C [] (bits w (PivotInteger.coverageNum s U ms)) []) (bits w 1).reverse 0 []):=by
  intro queue
  obtain ⟨n,hn,h⟩:=collect_source ms U w s 0 (Nat.zero_le _) hs h1 hcap hpow hfull
  simp only [Nat.sub_zero,prefix_zero,prefix_full] at hn h
  let c:=sourceOwner ms U w s C [] (bits w (PivotInteger.coverageNum s U ms)) []
  have h1':TM2.step machine (cfg (some .next) none c (bits w 1).reverse 0 [])=
    some (cfg (some .done) none c (bits w 1).reverse 0 []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  have h2':TM2.step machine (cfg (some .done) none c (bits w 1).reverse 0 [])=
    some (cfg none none c (bits w 1).reverse 0 []):=rfl
  change n≤C*stagePrice C ms.length queue.length w at hn
  exact ⟨n+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h (ticks_one h1')) (ticks_one h2')⟩

end SharpSparseBases.Algorithm.Binary.PivotCoverageLoop
