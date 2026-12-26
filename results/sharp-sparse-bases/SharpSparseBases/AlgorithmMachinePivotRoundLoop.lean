module
public import SharpSparseBases.AlgorithmMachinePivotDecisionSetup
public import SharpSparseBases.AlgorithmMachinePivotDecisionRetained
public import SharpSparseBases.AlgorithmMachinePivotChoiceApply
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
/-! Reuse the actual pivot-decision controller on the remaining literal
column queue. Only fixed templates are copied; every dirty scratch bank
is physically drained before rearming. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRoundLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Core:=PivotDecisionLayout.Bank
inductive Bank | core (b:Core) | seed (i:Fin 3) | setupWork | choices | nextU | nextB | work
  | apply (b:PivotChoiceApply.Bank)
deriving DecidableEq, Repr, Fintype
def keep:Bank→Bool
  | .core .queue|.core .quota|.core .minus|.core (.cost (.inl .weight))=>true
  | .seed _|.choices|.nextU|.nextB=>true
  | _=>false
abbrev K:=Fintype.card (FiniteDrain.Scratch keep)
inductive Move | u1 | u2 | b1 | b2 deriving DecidableEq,Repr,Fintype
inductive Phase | next | setup (p:PivotDecisionSetup.Phase) | decision (p:PivotDecisionLayout.Phase)
  | apply (p:PivotChoiceApply.Phase) | drain (p:FiniteDrain.Phase K) | move (k:Move) (p:ReverseMove.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def setupSlot:PivotDecisionSetup.Bank→Bank
  | .child b=>.core b | .source i=>.seed i | .work=>.setupWork
def setupLayout:Layout PivotDecisionSetup.Alphabet Alphabet:=
  ⟨⟨setupSlot,by intro a b h;cases a <;> cases b <;> simp_all [setupSlot]⟩,fun _=>Equiv.refl Bool⟩
def coreLayout:Layout PivotDecisionLayout.Alphabet Alphabet:=
  ⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def applySlot:PivotChoiceApply.Bank→Bank
  | .input=>.core (.branch .out) | .oldU=>.core .oldU | .newU=>.core .newU
  | .base=>.core (.cost (.inl .base)) | .weight=>.core (.cost (.inl .weight))
  | .choice=>.choices | .nextU=>.nextU | .nextB=>.nextB | b=>.apply b
def applyLayout:Layout PivotChoiceApply.Alphabet Alphabet:=
  ⟨⟨applySlot,by intro a b h;cases a <;> cases b <;> simp_all [applySlot]⟩,fun _=>Equiv.refl Bool⟩
def drainLayout:Layout (@FiniteDrain.Alphabet Bank) Alphabet:=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def moveSrc:Move→Bank
  | .u1=>.nextU | .u2=>.work | .b1=>.nextB | .b2=>.work
def moveDst:Move→Bank
  | .u1|.b1=>.work | .u2=>.core .oldU | .b2=>.core (.cost (.inl .base))
def moveSlot (k:Move):ReverseMove.Bank→Bank
  | .word=>moveSrc k | .out=>moveDst k
def moveLayout (k:Move):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot k,by intro a b h;cases k <;> cases a <;> cases b <;> simp_all [moveSlot,moveSrc,moveDst]⟩,fun _=>Equiv.refl Bool⟩
def moveNext:Move→Phase
  | .u1=>.move .u2 .move | .u2=>.move .b1 .move | .b1=>.move .b2 .move | .b2=>.next
noncomputable def machine:Phase→Stmt
  | .next=>.peek (.core .queue) (fun _ b=>b)
    (.branch (·=some true) (.load (fun _=>none) (.goto fun _=>.setup (.run (LocalRouteCopy.firstPhase 12)))) (.goto fun _=>.done))
  | .setup p=>relocate setupLayout .setup (fun _=>.decision (.count (.copy (.read false)))) (PivotDecisionSetup.machine p)
  | .decision p=>relocate coreLayout Phase.decision (fun _=>.apply .choose) (PivotDecisionLayout.machine p)
  | .apply p=>relocate applyLayout Phase.apply (fun _=>.drain (FiniteDrain.start K)) (PivotChoiceApply.machine p)
  | .drain p=>relocate drainLayout Phase.drain (fun _=>.move .u1 .move) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) p)
  | .move k p=>relocate (moveLayout k) (.move k) (fun _=>moveNext k) (ReverseMove.machine p)
  | .done=>.load (fun _=>none) .halt
def cfg (q:Option Phase) (v:Register) (s:Store):Cfg:=⟨q,v,s⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | next=>simp [machine,stackCalls]
  | setup p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | decision p=>rw [machine,relocate_calls];exact PivotDecisionLayout.stack_calls p
  | apply p=>rw [machine,relocate_calls];exact (PivotChoiceApply.stack_calls p).trans (by decide)
  | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | move k p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
def rawCore {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Core→List Bool
  | .queue=>TrialList.queueWire (ms.map Bitmap.mask)
  | .quota=>bits w s | .minus=>bits w (s-1)
  | .oldU=>Bitmap.mask U | .cost (.inl .base)=>bits w B | .cost (.inl .weight)=>bits w W
  | _=>[]
def ready {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ) (choices:List Bool):Store
  | .core b=>rawCore ms U w s B W b | .seed i=>PivotDecisionSetup.templates w C i
  | .choices=>choices | _=>[]
def initBound {C:ℕ} (ms:List (Finset (Fin C))) (w:ℕ) (choices:List Bool):ℕ:=
  (TrialList.queueWire (ms.map Bitmap.mask)).length+w+C+choices.length
set_option linter.unusedTactic false in
theorem ready_bound {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ) (choices:List Bool):
    Bounded (ready ms U w s B W choices) (initBound ms w choices):=by
  intro k
  cases k with
  | core b=>cases b with
    | cost b=>cases b with
      | inl b=>cases b <;> simp [ready,rawCore,initBound,bits_length] <;> omega
      | inr b=>simp [ready,rawCore,initBound]
    | _=>simp [ready,rawCore,initBound,bits_length,Bitmap.mask_length] <;> omega
  | seed i=>fin_cases i <;> simp [ready,PivotDecisionSetup.templates,initBound,bits_length] <;> omega
  | _=>simp [ready,initBound]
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
def moveAfter (k:Move) (s:Store):Store:=
  Function.update (Function.update s (moveSrc k) []) (moveDst k) ((s (moveSrc k)).reverse)
theorem moveRun (k:Move) (s:Store) (r:Register) (hempty:s (moveDst k)=[]):
    Ticks (TM2.step machine) ((s (moveSrc k)).length+2)
      (cfg (some (.move k .move)) r s) (cfg (some (moveNext k)) none (moveAfter k s)):=by
  have h:=ReverseMove.encoded (s (moveSrc k)) [] r
  simp only [List.append_nil] at h
  have hrel:Related (moveLayout k) (.move k) (fun _=>moveNext k)
      (ReverseMove.cfg (some .move) r (s (moveSrc k)) []) (cfg (some (.move k .move)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> first | rfl | exact hempty
  obtain ⟨t,ht,hp,hf⟩:=childRun (moveLayout k) (.move k) (fun _=>moveNext k) ReverseMove.machine (fun _=>rfl) (fun _=>rfl) h hrel
  have hne:moveSrc k≠moveDst k:=by cases k <;> decide
  have he:t=moveAfter k s:=by
    funext j
    by_cases h1:j=moveSrc k
    · subst j;have hh:=hp .word
      simpa [moveAfter,moveSlot,moveLayout,ReverseMove.owners,Function.update_of_ne hne] using hh
    · by_cases h2:j=moveDst k
      · subst j;have hh:=hp .out
        simpa [moveAfter,moveSlot,moveLayout,ReverseMove.owners] using hh
      · have hh:=hf j (by intro b;cases b <;> first | exact h1 | exact h2)
        simpa [moveAfter,Function.update_of_ne h1,Function.update_of_ne h2] using hh
  rw [he] at ht;exact ht
def prePrice {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (w s:ℕ):ℕ:=
  1+(PivotDecisionSetup.price w C+1)+PivotDecisionLayout.decisionPrice M ms w s+(2*C+11*w+16)
def roundPrice {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (w s:ℕ) (choices:List Bool):ℕ:=
  let p:=prePrice M ms w s
  p+Fintype.card Bank*(initBound (M::ms) w choices+4*p+1)+1+2*C+2*w+8
theorem encoded_round {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ)
    (choices:List Bool)
    (hs:0<s) (h1:1<2^w) (hs':s<2^w) (hB:B<2^w) (hW:W<2^w) (hn:(M::ms).length<2^w)
    (hpow:s^(M::ms).length<2^w) (hfull:C*s^(M::ms).length<2^w)
    (ha:PivotInteger.costNum s (B+W) W ms.length<2^w)
    (hb:PivotInteger.coverageNum s (U∪M) ms<2^w)
    (hc:s*PivotInteger.costNum s B W (M::ms).length<2^w)
    (hd:PivotInteger.coverageNum s U (M::ms)<2^w)
    (had:PivotInteger.costNum s (B+W) W ms.length*PivotInteger.coverageNum s U (M::ms)<2^w)
    (hcb:s*PivotInteger.costNum s B W (M::ms).length*PivotInteger.coverageNum s (U∪M) ms<2^w):
    let b:=PivotInteger.choose s B W U M ms
    ∃t≤roundPrice M ms w s choices,Ticks (TM2.step machine) t
      (cfg (some .next) none (ready (M::ms) U w s B W choices))
      (cfg (some .next) none (ready ms (if b then U∪M else U) w s (if b then B+W else B) W (b::choices))):=by
  intro b
  let start:=ready (M::ms) U w s B W choices
  have hnext:TM2.step machine (cfg (some .next) none start)=
    some (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 12)))) none start):=rfl
  have h0:=ticks_one hnext
  have hsetup:=PivotDecisionSetup.encoded_setup M ms U w s B W
  have hrel:Related setupLayout Phase.setup (fun _=>.decision (.count (.copy (.read false))))
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase 12))) none (PivotDecisionSetup.skeleton M ms U w s B W) (PivotDecisionSetup.templates w C))
      (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 12)))) none start):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j with
    | child k=>cases k with
      | cost k=>cases k with | inl k=>cases k <;> rfl | inr k=>rfl
      | _=>rfl
    | _=>rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun setupLayout Phase.setup (fun _=>.decision (.count (.copy (.read false))))
    PivotDecisionSetup.machine (fun _=>rfl) (fun _=>rfl) hsetup hrel
  obtain ⟨t2,ht2,o2,h2,hl2,hb2,hq2,hu2,hv2,hB2,hW2,hs2,hm2⟩:=
    PivotDecisionLayout.encoded_decision_retained M ms U w s B W hs h1 hs' hB hW hn hpow hfull ha hb hc hd had hcb
  rcases o2 with ⟨q2,v2,z2⟩;change q2=none at hl2;subst q2
  have hrel2:Related coreLayout Phase.decision (fun _=>.apply .choose)
      (PivotDecisionLayout.cfg (some (.count (.copy (.read false)))) none (PivotDecisionLayout.rawFrame M ms U w s B W))
      (cfg (some (.decision (.count (.copy (.read false))))) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];exact p1 (.child j)
  obtain ⟨a2,r2,p2,f2⟩:=childRun coreLayout Phase.decision (fun _=>.apply .choose)
    PivotDecisionLayout.machine (fun _=>rfl) (fun _=>rfl) h2 hrel2
  have hpres (j:Bank) (hn:∀k,j≠Bank.core k) (hs:∀k,j≠setupSlot k):a2 j=start j:=
    (f2 j hn).trans (f1 j hs)
  have hsum:B+W<2^w:=lt_of_le_of_lt (by
    unfold PivotInteger.costNum at ha ⊢
    have hh:B+W≤s*(B+W):=by
      simpa using Nat.mul_le_mul_right (B+W) (show 1≤s by omega)
    omega) ha
  obtain ⟨t3,ht3,v3,h3⟩:=PivotChoiceApply.encoded_apply U (U∪M) w B W b choices v2 hsum
  have hrel3:Related applyLayout Phase.apply (fun _=>.drain (FiniteDrain.start K))
      (PivotChoiceApply.cfg (some .choose) v2 [b] (Bitmap.mask U) (Bitmap.mask (U∪M)) [] (bits w B) (bits w W) [] choices [])
      (cfg (some (.apply .choose)) v2 a2):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id]
    cases j with
    | input=>exact (p2 _).trans hb2
    | oldU=>exact (p2 _).trans hu2
    | newU=>exact (p2 _).trans hv2
    | base=>exact (p2 _).trans hB2
    | weight=>exact (p2 _).trans hW2
    | choice=>exact hpres _ (by intro k h;cases h) (by intro k;cases k <;> intro h <;> cases h)
    | nextU=>exact hpres _ (by intro k h;cases h) (by intro k;cases k <;> intro h <;> cases h)
    | nextB=>exact hpres _ (by intro k h;cases h) (by intro k;cases k <;> intro h <;> cases h)
    | work=>exact hpres _ (by intro k h;cases h) (by intro k;cases k <;> intro h <;> cases h)
    | add k=>cases k <;> exact hpres _ (by intro j h;cases h) (by intro j;cases j <;> intro h <;> cases h)
  obtain ⟨a3,r3,p3,f3⟩:=childRun applyLayout Phase.apply (fun _=>.drain (FiniteDrain.start K))
    PivotChoiceApply.machine (fun _=>rfl) (fun _=>rfl) h3 hrel3
  let tpre:=1+(PivotDecisionSetup.price w C+1)+t2+t3
  have hpre:Ticks (TM2.step machine) tpre (cfg (some .next) none start)
      (cfg (some (.drain (FiniteDrain.start K))) v3 a3):=ticks_join (ticks_join (ticks_join h0 r1) r2) r3
  have htp:tpre≤prePrice M ms w s:=by unfold tpre prePrice;omega
  let L:=initBound (M::ms) w choices+4*tpre
  have hbound:∀k,(a3 k).length≤L:=by
    have hh:=CountedStackCompiler.run_bound machine hpre (initBound (M::ms) w choices) 4
      (ready_bound (M::ms) U w s B W choices) stack_calls
    simpa [L,Nat.mul_comm 4,Bounded,cfg] using hh
  obtain ⟨t4,ht4,o4,h4,hl4,hv4,hproj4⟩:=FiniteDrain.actual_clear keep a3 v3 L hbound
  rcases o4 with ⟨q4,v4,z4⟩;change q4=none at hl4;change v4=none at hv4;subst q4;subst v4
  have hrel4:Related drainLayout Phase.drain (fun _=>.move .u1 .move)
      (FiniteDrain.cfg (some (FiniteDrain.start K)) v3 a3)
      (cfg (some (.drain (FiniteDrain.start K))) v3 a3):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨a4,r4,p4,f4⟩:=childRun drainLayout Phase.drain (fun _=>.move .u1 .move)
    (FiniteDrain.machine (FiniteDrain.scratchSlots keep)) (fun _=>rfl) (fun _=>rfl) h4 hrel4
  let U':=if b then U∪M else U
  let B':=if b then B+W else B
  let target:=ready ms U' w s B' W (b::choices)
  let clean:Store:=Function.update (Function.update (Function.update (Function.update target (.core .oldU) []) (.core (.cost (.inl .base))) [])
    .nextU (Bitmap.mask U')) .nextB (bits w B')
  have ha4:a4=clean:=by
    funext j
    have hj: a4 j=(if keep j then a3 j else []) := (p4 j).trans (hproj4 j)
    rw [hj]
    cases j with
    | core k=>
      cases k with
      | queue=>
        have e:=f3 (.core .queue) (by intro k;cases k <;> simp [applyLayout,applySlot])
        change a3 (.core .queue)=clean (.core .queue)
        exact e.trans ((p2 .queue).trans hq2)
      | quota=>
        have e:=f3 (.core .quota) (by intro k;cases k <;> simp [applyLayout,applySlot])
        change a3 (.core .quota)=clean (.core .quota)
        exact e.trans ((p2 .quota).trans hs2)
      | minus=>
        have e:=f3 (.core .minus) (by intro k;cases k <;> simp [applyLayout,applySlot])
        change a3 (.core .minus)=clean (.core .minus)
        exact e.trans ((p2 .minus).trans hm2)
      | cost k=>cases k with
        | inl k=>cases k <;> first | rfl | exact p3 .weight
        | inr k=>rfl
      | _=>rfl
    | seed i=>
      have e:=f3 (.seed i) (by intro k;cases k <;> intro h <;> cases h)
      change a3 (.seed i)=clean (.seed i)
      rw [e,f2 (.seed i) (by intro k h;cases h)]
      exact p1 (.source i)
    | choices=>exact p3 .choice
    | nextU=>exact p3 .nextU
    | nextB=>exact p3 .nextB
    | _=>rfl
  rw [ha4] at r4
  let a5:=moveAfter .u1 clean
  let a6:=moveAfter .u2 a5
  let a7:=moveAfter .b1 a6
  let a8:=moveAfter .b2 a7
  have r5:=moveRun .u1 clean none (by rfl)
  have r6:=moveRun .u2 a5 none (by rfl)
  have r7:=moveRun .b1 a6 none (by rfl)
  have r8:=moveRun .b2 a7 none (by rfl)
  have e5:(clean (moveSrc .u1)).length=C:=by simp [clean,moveSrc,Bitmap.mask_length]
  have e6:(a5 (moveSrc .u2)).length=C:=by simp [a5,moveAfter,moveSrc,moveDst,clean,Bitmap.mask_length]
  have e7:(a6 (moveSrc .b1)).length=w:=by simp [a6,a5,moveAfter,moveSrc,moveDst,clean,bits_length]
  have e8:(a7 (moveSrc .b2)).length=w:=by simp [a7,a6,a5,moveAfter,moveSrc,moveDst,clean,bits_length]
  rw [e5] at r5;rw [e6] at r6;rw [e7] at r7;rw [e8] at r8
  have hfinish:a8=target:=by
    funext k
    cases k with
    | core k=>cases k with
      | cost k=>cases k with
        | inl k=>cases k <;> simp [a8,a7,a6,a5,moveAfter,moveSrc,moveDst,clean,target,ready,rawCore]
        | inr k=>rfl
      | _=>simp [a8,a7,a6,a5,moveAfter,moveSrc,moveDst,clean,target,ready,rawCore]
    | _=>simp [a8,a7,a6,a5,moveAfter,moveSrc,moveDst,clean,target,ready]
  change Ticks (TM2.step machine) (w+2) (cfg (some (.move .b2 .move)) none a7) (cfg (some .next) none a8) at r8
  rw [hfinish] at r8
  refine ⟨tpre+t4+(C+2)+(C+2)+(w+2)+(w+2),?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hpre r4) r5) r6) r7) r8⟩
  dsimp only [roundPrice]
  have hL : L ≤ initBound (M::ms) w choices+4*prePrice M ms w s:=by unfold L;omega
  have hlt:t4≤Fintype.card Bank*(initBound (M::ms) w choices+4*prePrice M ms w s+1)+1:=
    ht4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hL 1)) 1)
  omega
end SharpSparseBases.Algorithm.Binary.PivotRoundLoop
