module
public import SharpSparseBases.AlgorithmMachineFieldEmit
public import SharpSparseBases.AlgorithmMachineRoundSource
import Mathlib.Tactic
/-! Actual candidate record serialization, using paid field emitters
on the already-computed ratio numerator, denominator, selected box
and served mask. The output is the exact positive record wire consumed
by the repeated BestScan/Round controller, not supplied preencoded. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RecordEmit
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | num | den | box | marks | payload | out | rev | count
deriving DecidableEq, Repr, Fintype
inductive Stage | marks | box | payload | den | num deriving DecidableEq, Repr, Fintype
inductive Phase | emit (s:Stage) (p:FieldEmit.Phase) | marker | done deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.emit .marks .read⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def source : Stage→Bank
  | .marks=>.marks | .box=>.box | .payload=>.payload | .den=>.den | .num=>.num
def target : Stage→Bank
  | .marks|.box=>.payload | _=>.out
def slot (s:Stage):FieldEmit.Bank→Bank
  | .word=>source s | .out=>target s | .count=>.count | .rev=>.rev
def layout (s:Stage):Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨slot s,by intro a b h;cases s <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def next (s:Stage) (_:Register):Phase:=
  match s with
  | .marks=>.emit .box .read
  | .box=>.emit .payload .read
  | .payload=>.emit .den .read
  | .den=>.emit .num .read
  | .num=>.marker
def machine:Phase→Stmt
  | .emit s p=>relocate (layout s) (Phase.emit s) (next s) (FieldEmit.machine p)
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt
def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def owners (num den box marks payload out:List Bool):Bank→List Bool
  | .num=>num | .den=>den | .box=>box | .marks=>marks | .payload=>payload | .out=>out | _=>[]

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | emit s p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | marker=>decide
  | done=>decide

def transformed (s:Stage) (st:Bank→List Bool):Bank→List Bool:=
  Function.update (Function.update st (source s) []) (target s) (FieldParse.wire (st (source s))++st (target s))

set_option linter.unusedSimpArgs false in
theorem stageRun (s:Stage) (st:Bank→List Bool) (r:Register)
    (hrev:st .rev=[]) (hcount:st .count=[]) :
    Ticks (TM2.step machine) (3*(st (source s)).length+5)
      (state (some (.emit s .read)) r st)
      (state (some (next s none)) none (transformed s st)) := by
  have h:=FieldEmit.encoded_field (st (source s)) (st (target s)) r
  have hrel:Related (layout s) (Phase.emit s) (next s)
      (FieldEmit.cfg (some .read) r (st (source s)) [] [] (st (target s)))
      (state (some (.emit s .read)) r st):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id]
    all_goals first | rfl | exact hrev | exact hcount
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next (layout s) (Phase.emit s) (next s) FieldEmit.machine machine (fun _=>rfl) h hrel
  have H:t=transformed s st:=by
    funext j
    by_cases hJ:∃k,j=(layout s).slot k
    · obtain ⟨k,rfl⟩:=hJ
      have ek:=congrFun he k
      change List.map id _ = _ at ek
      rw [List.map_id] at ek
      cases s <;> cases k <;> simpa [transformed,layout,slot,source,target,FieldEmit.owners,hrev,hcount,Function.update] using ek
    · have hd:∀k,j≠(layout s).slot k:=fun k hk=>hJ ⟨k,hk⟩
      rw [hframe j hd]
      unfold transformed
      have h1:j≠target s:=hd .out
      have h2:j≠source s:=hd .word
      rw [Function.update_of_ne h1,Function.update_of_ne h2]
      rfl
  rw [H] at ht
  exact ht

theorem transformed_marks (num den box marks payload out:List Bool) :
    transformed .marks (owners num den box marks payload out)=owners num den box [] (FieldParse.wire marks++payload) out:=by
  funext k;cases k <;> rfl
theorem transformed_box (num den box payload out:List Bool) :
    transformed .box (owners num den box [] payload out)=owners num den [] [] (FieldParse.wire box++payload) out:=by
  funext k;cases k <;> rfl
theorem transformed_payload (num den payload out:List Bool) :
    transformed .payload (owners num den [] [] payload out)=owners num den [] [] [] (FieldParse.wire payload++out):=by
  funext k;cases k <;> rfl
theorem transformed_den (num den out:List Bool) :
    transformed .den (owners num den [] [] [] out)=owners num [] [] [] [] (FieldParse.wire den++out):=by
  funext k;cases k <;> rfl
theorem transformed_num (num out:List Bool) :
    transformed .num (owners num [] [] [] [] out)=owners [] [] [] [] [] (FieldParse.wire num++out):=by
  funext k;cases k <;> rfl

theorem markerStep (out:List Bool) : TM2.step machine (state (some .marker) none (owners [] [] [] [] [] out))=
    some (state (some .done) none (owners [] [] [] [] [] (true::out))) := by
  simp [TM2.step,TM2.stepAux,machine,state,owners]
  funext k;cases k <;> rfl

def clock (w K C:ℕ):ℕ:=9*(K+C)+6*w+33

theorem encoded_record (w:ℕ) (n d:ℕ) (box marks tail:List Bool):
    let a:BestScan.Record:=⟨n,d,Round.payload box marks⟩
    Ticks (TM2.step machine) (clock w box.length marks.length)
      (state (some (.emit .marks .read)) none (owners (bits w n) (bits w d) box marks [] tail))
      (state none none (owners [] [] [] [] [] (true::(BestLoad.wire w a++tail)))) := by
  intro a
  let payload:=Round.payload box marks
  have h1:=stageRun .marks (owners (bits w n) (bits w d) box marks [] tail) none rfl rfl
  rw [transformed_marks,List.append_nil] at h1
  have h2:=stageRun .box (owners (bits w n) (bits w d) box [] (FieldParse.wire marks) tail) none rfl rfl
  rw [transformed_box] at h2
  have h3:=stageRun .payload (owners (bits w n) (bits w d) [] [] payload tail) none rfl rfl
  rw [transformed_payload] at h3
  have h4:=stageRun .den (owners (bits w n) (bits w d) [] [] [] (FieldParse.wire payload++tail)) none rfl rfl
  rw [transformed_den] at h4
  have h5:=stageRun .num (owners (bits w n) [] [] [] [] (FieldParse.wire (bits w d)++(FieldParse.wire payload++tail))) none rfl rfl
  rw [transformed_num] at h5
  have h6:=ticks_one (markerStep (FieldParse.wire (bits w n)++(FieldParse.wire (bits w d)++(FieldParse.wire payload++tail))))
  have h7:TM2.step machine (state (some .done) none (owners [] [] [] [] [] (true::(FieldParse.wire (bits w n)++(FieldParse.wire (bits w d)++(FieldParse.wire payload++tail))))))=
      some (state none none (owners [] [] [] [] [] (true::(FieldParse.wire (bits w n)++(FieldParse.wire (bits w d)++(FieldParse.wire payload++tail)))))):=rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) (ticks_one h7)
  have hc:3*marks.length+5+(3*box.length+5)+(3*payload.length+5)+(3*w+5)+(3*w+5)+1+1=clock w box.length marks.length:=by
    simp [clock,payload,Round.payload,FieldParse.wire]
    omega
  simp only [owners,source,bits_length] at H
  rw [hc] at H
  simpa [a,BestLoad.wire,BestLoad.word,List.append_assoc,payload] using H

end SharpSparseBases.Algorithm.Binary.RecordEmit
