module
public import SharpSparseBases.AlgorithmMachinePivotDecisionRun
public import SharpSparseBases.AlgorithmMachineAddPair
import Mathlib.Tactic
/-! Consume the actual decision bit. Pay for selected covered-mask
copy and exact selected-base addition. Append the physical bit to the
reverse selected-column trace; no computed value is installed by the
controller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotChoiceApply
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | input | oldU | newU | nextU | base | weight | nextB | choice
  | add (b:AddPair.Bank) | work
deriving DecidableEq, Repr, Fintype
inductive Phase | choose | copyMask (b:Bool) (p:CompactCopy.Phase) | copyWeight (p:CompactCopy.Phase)
  | copyBase (p:CompactCopy.Phase) | add (p:AddPair.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def maskSlot (b:Bool):CompactCopy.Bank→Bank
  | .source=>if b then .newU else .oldU | .work=>.work | .out=>.nextU
def weightSlot:CompactCopy.Bank→Bank
  | .source=>.weight | .work=>.work | .out=>.add .y
def baseSlot:CompactCopy.Bank→Bank
  | .source=>.base | .work=>.work | .out=>.nextB
def addSlot:AddPair.Bank→Bank
  | .x=>.base | .out=>.nextB | b=>.add b
def maskLayout (b:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨maskSlot b,by cases b <;> decide⟩,fun _=>Equiv.refl Bool⟩
def weightLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨weightSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def baseLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨baseSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def addLayout:Layout AddPair.Alphabet Alphabet:=
  ⟨⟨addSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def maskNext (b:Bool):Phase:=if b then .copyWeight .take else .copyBase .take
def machine:Phase→Stmt
  | .choose=>.pop .input (fun _ b=>b) (.push .choice (fun b=>b.getD false) (.goto fun b=>.copyMask (b.getD false) .take))
  | .copyMask b p=>relocate (maskLayout b) (.copyMask b) (fun _=>maskNext b) (CompactCopy.machine p)
  | .copyWeight p=>relocate weightLayout .copyWeight (fun _=>.add (.pack .first)) (CompactCopy.machine p)
  | .copyBase p=>relocate baseLayout .copyBase (fun _=>.done) (CompactCopy.machine p)
  | .add p=>relocate addLayout .add (fun _=>.done) (AddPair.machine p)
  | .done=>.halt
def owners (i U V outU B W outB choices y:List Bool):Bank→List Bool
  | .input=>i | .oldU=>U | .newU=>V | .nextU=>outU | .base=>B | .weight=>W | .nextB=>outB
  | .choice=>choices | .add .y=>y | _=>[]
def cfg (p:Option Phase) (r:Register) (i U V outU B W outB choices y:List Bool):Cfg:=
  ⟨p,r,owners i U V outU B W outB choices y⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copyMask b p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | copyWeight p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | copyBase p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | add p=>rw [machine,relocate_calls];exact AddPair.stack_calls p
  | _=>decide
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

theorem chooseStep (b:Bool) (U V B W choices:List Bool) (r:Register):
    TM2.step machine (cfg (some .choose) r [b] U V [] B W [] choices [])=
      some (cfg (some (.copyMask b .take)) (some b) [] U V [] B W [] (b::choices) []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext k;cases k with | add k=>cases k <;> rfl | _=>rfl
theorem maskRun (b:Bool) (U V B W choices:List Bool):
    Ticks (TM2.step machine) (2*(if b then V else U).length+3)
      (cfg (some (.copyMask b .take)) (some b) [] U V [] B W [] choices [])
      (cfg (some (maskNext b)) none [] U V (if b then V else U) B W [] choices []):=by
  have h:=CompactCopy.encoded_copy (if b then V else U) [] (some b)
  simp only [List.append_nil] at h
  apply liftExact (maskLayout b) (.copyMask b) (fun _=>maskNext b) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases b <;> cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases b <;> cases k <;> rfl
  · intro j hj;cases j with | add k=>cases k <;> rfl | _=>first | rfl | exact (hj .out rfl).elim
theorem weightRun (U V outU B W choices:List Bool):
    Ticks (TM2.step machine) (2*W.length+3)
      (cfg (some (.copyWeight .take)) none [] U V outU B W [] choices [])
      (cfg (some (.add (.pack .first))) none [] U V outU B W [] choices W):=by
  have h:=CompactCopy.encoded_copy W [] none
  simp only [List.append_nil] at h
  apply liftExact weightLayout .copyWeight (fun _=>.add (.pack .first)) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | add b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem baseRun (U V outU B W choices:List Bool):
    Ticks (TM2.step machine) (2*B.length+3)
      (cfg (some (.copyBase .take)) none [] U V outU B W [] choices [])
      (cfg (some .done) none [] U V outU B W B choices []):=by
  have h:=CompactCopy.encoded_copy B [] none
  simp only [List.append_nil] at h
  apply liftExact baseLayout .copyBase (fun _=>.done) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with | add k=>cases k <;> rfl | _=>first | rfl | exact (hj .out rfl).elim
theorem addRun (U V outU choices:List Bool) (w B W:ℕ) (h:B+W<2^w):
    ∃t≤9*w+7,∃v,Ticks (TM2.step machine) t
      (cfg (some (.add (.pack .first))) none [] U V outU (bits w B) (bits w W) [] choices (bits w W))
      (cfg (some .done) v [] U V outU [] (bits w W) (bits w (B+W)) choices []):=by
  obtain ⟨t,ht,v,hr⟩:=AddPair.encoded w B W h none
  refine ⟨t,ht,v,?_⟩
  apply liftExact addLayout .add (fun _=>.done) AddPair.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | add k=>cases k <;> first | rfl | exact (hj .y rfl).elim
    | _=>first | rfl | exact (hj .x rfl).elim | exact (hj .out rfl).elim
theorem encoded_apply {C:ℕ} (U V:Finset (Fin C)) (w B W:ℕ) (b:Bool) (choices:List Bool) (r:Register)
    (h:B+W<2^w):
    ∃t≤2*C+11*w+16,∃v,Ticks (TM2.step machine) t
      (cfg (some .choose) r [b] (Bitmap.mask U) (Bitmap.mask V) [] (bits w B) (bits w W) [] choices [])
      (cfg none v [] (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask (if b then V else U))
        (if b then [] else bits w B) (bits w W) (bits w (if b then B+W else B)) (b::choices) []):=by
  have h0:=ticks_one (chooseStep b (Bitmap.mask U) (Bitmap.mask V) (bits w B) (bits w W) choices r)
  have h1:=maskRun b (Bitmap.mask U) (Bitmap.mask V) (bits w B) (bits w W) (b::choices)
  cases b
  · have h2:=baseRun (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask U) (bits w B) (bits w W) (false::choices)
    have h3:TM2.step machine (cfg (some .done) none [] (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask U) (bits w B) (bits w W) (bits w B) (false::choices) [])=
      some (cfg none none [] (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask U) (bits w B) (bits w W) (bits w B) (false::choices) []):=rfl
    simp only [Bool.false_eq_true,ite_false,Bitmap.mask_length,bits_length] at h1 h2 ⊢
    exact ⟨_,by omega,none,ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)⟩
  · have h2:=weightRun (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask V) (bits w B) (bits w W) (true::choices)
    obtain ⟨t,ht,v,h3⟩:=addRun (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask V) (true::choices) w B W h
    have h4:TM2.step machine (cfg (some .done) v [] (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask V) [] (bits w W) (bits w (B+W)) (true::choices) [])=
      some (cfg none v [] (Bitmap.mask U) (Bitmap.mask V) (Bitmap.mask V) [] (bits w W) (bits w (B+W)) (true::choices) []):=rfl
    simp only [ite_true,Bitmap.mask_length,bits_length] at h1 h2 ⊢
    exact ⟨_,by omega,v,ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) (ticks_one h4)⟩
end SharpSparseBases.Algorithm.Binary.PivotChoiceApply
