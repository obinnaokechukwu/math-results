module
public import SharpSparseBases.AlgorithmMachineTrialList
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic
/-! Actual head mark field removed from the literal suffix stream. Copy
current covered mask and take its union with the parsed mark field.
Both old and new covered masks are retained for the physical branch. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotHeadUnion
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | parse (b:FieldParse.Bank) | bitmap (b:Bitmap.Bank) | original | work
deriving DecidableEq, Repr, Fintype
inductive Phase | next | parse (p:FieldParse.Phase) | copy (p:CompactCopy.Phase) | union (p:Bitmap.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseSlot:FieldParse.Bank→Bank
  | .out=>.bitmap .right | b=>.parse b
def parseLayout:Layout FieldParse.Alphabet Alphabet:=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> simp_all [parseSlot]⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank
  | .source=>.original | .out=>.bitmap .left | .work=>.work
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
def unionLayout:Layout Bitmap.Alphabet Alphabet:=
  ⟨⟨Bank.bitmap,fun _ _ h=>Bank.bitmap.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .next=>.pop (.parse .stream) (fun _ b=>b) (.branch (·=some true) (.goto fun _=>.parse (.length false)) (.goto fun _=>.done))
  | .parse p=>relocate parseLayout Phase.parse (fun _=>.copy .take) (FieldParse.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.union (.first .union)) (CompactCopy.machine p)
  | .union p=>relocate unionLayout Phase.union (fun _=>.done) (Bitmap.machine p)
  | .done=>.halt
def owners (queue old left right out:List Bool):Bank→List Bool
  | .parse b=>FieldParse.owners queue [] [] [] b
  | .bitmap b=>Bitmap.owners left right [] out b
  | .original=>old | .work=>[]
def cfg (q:Option Phase) (v:Register) (queue old left right out:List Bool):Cfg:=⟨q,v,owners queue old left right out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | union p=>rw [machine,relocate_calls];exact (Bitmap.stack_calls p).trans (by decide)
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

theorem parseRun (M tail U:List Bool):
    Ticks (TM2.step machine) (4*M.length+5)
      (cfg (some .next) none (true::FieldParse.wire M++tail) U [] [] [])
      (cfg (some (.copy .take)) none tail U [] M []):=by
  have h0:TM2.step machine (cfg (some .next) none (true::FieldParse.wire M++tail) U [] [] [])=
    some (cfg (some (.parse (.length false))) (some true) (FieldParse.wire M++tail) U [] [] []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,FieldParse.owners]
    funext k;cases k with | parse b=>cases b <;> rfl | _=>rfl
  have h1:Ticks (TM2.step machine) (4*M.length+4)
      (cfg (some (.parse (.length false))) (some true) (FieldParse.wire M++tail) U [] [] [])
      (cfg (some (.copy .take)) none tail U [] M []):=by
    apply liftExact parseLayout Phase.parse (fun _=>.copy .take) FieldParse.machine (fun _=>rfl) (FieldParse.encoded_forward_field M tail (some true))
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · intro j hj;cases j with
      | parse b=>cases b <;> first | rfl | exact (hj .stream rfl).elim
      | bitmap b=>cases b <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
  simpa [Nat.add_comm 1] using ticks_join (ticks_one h0) h1
theorem copyRun (tail U M:List Bool):
    Ticks (TM2.step machine) (2*U.length+3)
      (cfg (some (.copy .take)) none tail U [] M [])
      (cfg (some (.union (.first .union))) none tail U U M []):=by
  have h:=CompactCopy.encoded_copy U [] none
  simp only [List.append_nil] at h
  apply liftExact copyLayout Phase.copy (fun _=>.union (.first .union)) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | bitmap b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem unionRun {C:ℕ} (tail:List Bool) (U M:Finset (Fin C)):
    Ticks (TM2.step machine) (3*C+3)
      (cfg (some (.union (.first .union))) none tail (Bitmap.mask U) (Bitmap.mask U) (Bitmap.mask M) [])
      (cfg (some .done) none tail (Bitmap.mask U) [] [] (Bitmap.mask (U∪M))):=by
  apply liftExact unionLayout Phase.union (fun _=>.done) Bitmap.machine (fun _=>rfl) (Bitmap.encoded_union U M none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | bitmap b=>exact (hj b rfl).elim
    | _=>rfl
theorem encoded_union {C:ℕ} (U M:Finset (Fin C)) (ms:List (Finset (Fin C))):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    Ticks (TM2.step machine) (9*C+12)
      (cfg (some .next) none (TrialList.queueWire ((M::ms).map Bitmap.mask)) (Bitmap.mask U) [] [] [])
      (cfg none none queue (Bitmap.mask U) [] [] (Bitmap.mask (U∪M))):=by
  intro queue
  have h1:=parseRun (Bitmap.mask M) queue (Bitmap.mask U)
  have h2:=copyRun queue (Bitmap.mask U) (Bitmap.mask M)
  have h3:=unionRun queue U M
  have h4:TM2.step machine (cfg (some .done) none queue (Bitmap.mask U) [] [] (Bitmap.mask (U∪M)))=
    some (cfg none none queue (Bitmap.mask U) [] [] (Bitmap.mask (U∪M))):=rfl
  simp only [Bitmap.mask_length] at h1 h2
  convert ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4) using 1
  · omega
  · rfl
end SharpSparseBases.Algorithm.Binary.PivotHeadUnion
