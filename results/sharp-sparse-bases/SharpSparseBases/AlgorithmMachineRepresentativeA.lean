module
public import SharpSparseBases.AlgorithmMachineRepresentativeMinSource
public import SharpSparseBases.AlgorithmMachineUnaryCeilDiv
import Mathlib.Tactic
/-! Physically count the actual retained incidence minimum and compute
the source A by paid unary ceiling division. The V axis-capacity token
row is a physical input; its generation is a separate stage. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RepresentativeA
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy
inductive Bank | min (b:RepresentativeMin.Bank) | div (b:UnaryCeilDiv.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | min (p:RepresentativeMin.Phase) | div (p:UnaryCeilDiv.Phase) | done
deriving DecidableEq, Repr, Fintype
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def minLayout:Layout RepresentativeMin.Alphabet Alphabet:=
  ⟨⟨Bank.min,fun _ _ h=>Bank.min.inj h⟩,fun _=>Equiv.refl Bool⟩
def divSlot:UnaryCeilDiv.Bank→Bank | .divisor=>.min .least | b=>.div b
def divLayout:Layout UnaryCeilDiv.Alphabet Alphabet:=
  ⟨⟨divSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .min p=>relocate minLayout Phase.min (fun _=>.div .start) (RepresentativeMin.machine p)
  | .div p=>relocate divLayout Phase.div (fun _=>.done) (UnaryCeilDiv.machine p)
  | .done=>.halt
def owners (wire:List Bool) (least V A:ℕ):Bank→List Bool
  | .min b=>RepresentativeMin.owners wire [] 0 least b
  | .div .numerator=>UnaryCeilDiv.tok V
  | .div .out=>UnaryCeilDiv.tok A
  | _=>[]
def cfg (p:Option Phase) (v:Register) (wire:List Bool) (least V A:ℕ):Cfg:=⟨p,v,owners wire least V A⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | min p=>rw [machine,relocate_calls];exact RepresentativeMin.stack_calls p
  | div p=>rw [machine,relocate_calls];exact UnaryCeilDiv.stack_calls p
  | done=>decide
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

theorem minRun (qs:List Recount.Request) (B V:ℕ) (hQ:∀q∈qs,q.length≤B):
    ∃n≤RepresentativeMin.clock qs B,Ticks (TM2.step machine) n
      (cfg (some (.min (.next false))) none (Recount.recountWire qs) 0 V 0)
      (cfg (some (.div .start)) none (Recount.recountWire qs) (RepresentativeMin.foldMin false 0 qs) V 0):=by
  obtain ⟨n,hn,h⟩:=RepresentativeMin.encoded_minimum qs B hQ
  refine ⟨n,hn,?_⟩
  apply liftExact minLayout Phase.min (fun _=>.div .start) RepresentativeMin.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | min b=>exact (hj b rfl).elim
    | div b=>cases b <;> rfl

theorem divRun (wire:List Bool) (V m:ℕ) (hm:0<m):
    ∃n≤(V+1)*(3*m+5)+1,Ticks (TM2.step machine) n
      (cfg (some (.div .start)) none wire m V 0)
      (cfg (some .done) none wire m 0 (UnaryCeilDiv.ceilCount V m)):=by
  obtain ⟨n,hn,h⟩:=UnaryCeilDiv.encoded_ceil V m hm
  refine ⟨n,hn,?_⟩
  apply liftExact divLayout Phase.div (fun _=>.done) UnaryCeilDiv.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | min b=>cases b <;> rfl
    | div b=>cases b <;> first | rfl | exact (hj .out rfl).elim | exact (hj .numerator rfl).elim

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

theorem encoded_actualA (order:List (Recount.Label R N Z))
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hnd:∀c,(input c).Nodup)
    (B V:ℕ) (hB:∀c,(orderedThin input c).card≤B) (hm:0<representativeMin (orderedThin input)):
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
    let m:=representativeMin (orderedThin input)
    ∃n≤RepresentativeMin.clock qs B+(V+1)*(3*m+5)+2,Ticks (TM2.step machine) n
      (cfg (some (.min (.next false))) none (Recount.recountWire qs) 0 V 0)
      (cfg none none (Recount.recountWire qs) m 0 (actualA V (orderedThin input))) :=by
  intro qs m
  have hQ:∀q∈qs,q.length≤B:=by
    intro q hq
    obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hq
    simpa [List.length_map,←RepresentativeMin.retained_card_eq_length input hnd] using hB c
  obtain ⟨n,hn,h1⟩:=minRun qs B V hQ
  rw [RepresentativeMin.actual_minimum order input hnd] at h1
  obtain ⟨t,ht,h2⟩:=divRun (Recount.recountWire qs) V m hm
  rw [UnaryCeilDiv.ceilCount_eq_rat V m hm] at h2
  have h3:TM2.step machine (cfg (some .done) none (Recount.recountWire qs) m 0 (actualA V (orderedThin input)))=
    some (cfg none none (Recount.recountWire qs) m 0 (actualA V (orderedThin input))):=rfl
  exact ⟨n+t+1,by omega,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

end SharpSparseBases.Algorithm.Binary.RepresentativeA
