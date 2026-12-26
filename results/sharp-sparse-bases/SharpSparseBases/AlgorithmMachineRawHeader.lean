module
public import SharpSparseBases.AlgorithmMachineFieldParse
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Actual fixed-arity binary header parser. Each field is a raw unary
length-framed bit word, consumed and physically emitted in its dedicated
owner. The untouched suffix is the original binary sparse incidence.
Arity is fixed by h, not numerical input size. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawHeader
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank (K:ℕ) | stream | count | rev | field (i:Fin K)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | parse (i:Fin K) (q:FieldParse.Phase) | done
deriving DecidableEq,Repr,Fintype
instance (K:ℕ):Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet (K:ℕ) (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet K) (Phase K) Register
variable {K:ℕ}
def slot (i:Fin K):FieldParse.Bank→Bank K
  | .stream=>.stream | .count=>.count | .rev=>.rev | .out=>.field i
def layout (i:Fin K):Layout FieldParse.Alphabet (Alphabet K):=
  ⟨⟨slot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (K j:ℕ):Phase K:=if hj:j<K then .parse ⟨j,hj⟩ (.length false) else .done
def machine : Phase K→Stmt K
  | .parse i q=>relocate (layout i) (Phase.parse i) (fun _=>phaseAt K (i.val+1)) (FieldParse.machine q)
  | .done=>.halt

def owners (raw count rev:List Bool) (fields:Fin K→List Bool):Bank K→List Bool
  | .stream=>raw | .count=>count | .rev=>rev | .field i=>fields i
def cfg (p:Option (Phase K)) (r:Register) (raw count rev:List Bool) (fields:Fin K→List Bool):Cfg K:=
  ⟨p,r,owners raw count rev fields⟩
def clean (p:Option (Phase K)) (r:Register) (raw:List Bool) (fields:Fin K→List Bool):Cfg K:=cfg p r raw [] [] fields

theorem stack_calls (p:Phase K):stackCalls (machine p)≤2:=by
  cases p with
  | parse i q=>rw [machine,relocate_calls];exact FieldParse.stack_calls q
  | done=>simp [machine,stackCalls]

theorem oneField (i:Fin K) (x tail:List Bool) (fields:Fin K→List Bool) (h:fields i=[]) :
    Ticks (TM2.step machine) (4*x.length+4)
      (clean (some (.parse i (.length false))) none (FieldParse.wire x++tail) fields)
      (clean (some (phaseAt K (i.val+1))) none tail (Function.update fields i x)):=by
  have hT:=FieldParse.encoded_forward_field x tail none
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (layout i) (Phase.parse i) (fun _=>phaseAt K (i.val+1))
    FieldParse.machine machine (fun _=>rfl) hT (b:=clean (some (.parse i (.length false))) none (FieldParse.wire x++tail) fields) (by
      refine ⟨rfl,rfl,?_⟩
      funext k
      change List.map id _=_
      rw [List.map_id]
      cases k <;> first | rfl | exact h)
  have he:s=owners tail [] [] (Function.update fields i x):=by
    funext j
    cases j with
    | stream=>
      have hh:=congrFun hp FieldParse.Bank.stream
      change List.map id (s .stream)=_ at hh
      rw [List.map_id] at hh
      exact hh
    | count=>
      have hh:=congrFun hp FieldParse.Bank.count
      change List.map id (s .count)=_ at hh
      rw [List.map_id] at hh
      exact hh
    | rev=>
      have hh:=congrFun hp FieldParse.Bank.rev
      change List.map id (s .rev)=_ at hh
      rw [List.map_id] at hh
      exact hh
    | field j=>
      by_cases hj:j=i
      · subst j
        have hh:=congrFun hp FieldParse.Bank.out
        change List.map id (s (.field i))=x at hh
        rw [List.map_id] at hh
        simpa [owners,Function.update_self] using hh
      · have hh:=hf (.field j) (fun k hk=>by cases k <;> first | exact hj (Bank.field.inj hk) | cases hk)
        simpa [owners,clean,cfg,Function.update_of_ne hj] using hh
  rw [he] at hs
  exact hs

def pending (fields:Fin K→List Bool) (j:ℕ):List (List Bool):=(List.ofFn fields).drop j
def wireFrom (fields:Fin K→List Bool) (j:ℕ):List Bool:=(pending fields j).flatMap FieldParse.wire
def costFrom (fields:Fin K→List Bool) (j:ℕ):ℕ:=((pending fields j).map fun x=>4*x.length+4).sum
def loaded (fields:Fin K→List Bool) (j:ℕ) (i:Fin K):List Bool:=if i.val<j then fields i else []

theorem pending_step (fields:Fin K→List Bool) (j:ℕ) (hj:j<K):
    pending fields j=fields ⟨j,hj⟩::pending fields (j+1):=by
  unfold pending
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp

theorem loaded_step (fields:Fin K→List Bool) (j:ℕ) (hj:j<K):
    Function.update (loaded fields j) ⟨j,hj⟩ (fields ⟨j,hj⟩)=loaded fields (j+1):=by
  funext i
  by_cases he:i.val=j
  · have hi:i=⟨j,hj⟩:=Fin.ext he
    subst i
    simp [loaded]
  · have hi:i≠⟨j,hj⟩:=fun eq=>he (congrArg Fin.val eq)
    rw [Function.update_of_ne hi]
    have hh:i.val<j↔i.val<j+1:=by omega
    simp [loaded,hh]

theorem runFrom (fields:Fin K→List Bool) (tail:List Bool) (j n:ℕ) (h:j+n=K):
    Ticks (TM2.step machine) (costFrom fields j)
      (clean (some (phaseAt K j)) none (wireFrom fields j++tail) (loaded fields j))
      (clean (some .done) none tail fields):=by
  induction n generalizing j with
  | zero=>
    have hj:j=K:=by omega
    subst j
    have hp:pending fields K=[]:=by unfold pending;apply List.drop_eq_nil_of_le; simp
    have hl:loaded fields K=fields:=by funext i;simp [loaded,i.isLt]
    simp [phaseAt,wireFrom,costFrom,hp,hl]
    exact Ticks.nil _
  | succ n ih=>
    have hj:j<K:=by omega
    have hp:=pending_step fields j hj
    have hw:wireFrom fields j=FieldParse.wire (fields ⟨j,hj⟩)++wireFrom fields (j+1):=by rw [wireFrom,hp];rfl
    have hc:costFrom fields j=4*(fields ⟨j,hj⟩).length+4+costFrom fields (j+1):=by rw [costFrom,hp];rfl
    have h1:=oneField ⟨j,hj⟩ (fields ⟨j,hj⟩) (wireFrom fields (j+1)++tail) (loaded fields j) (by simp [loaded])
    rw [loaded_step fields j hj] at h1
    have h2:=ih (j+1) (by omega)
    rw [hw,hc,List.append_assoc,phaseAt,dite_eq_left hj]
    exact ticks_join h1 h2

def input (fields:Fin K→List Bool) (tail:List Bool):Cfg K:=
  clean (some (phaseAt K 0)) none (wireFrom fields 0++tail) (fun _=>[])
def output (fields:Fin K→List Bool) (tail:List Bool):Cfg K:=clean none none tail fields

theorem encoded_header (fields:Fin K→List Bool) (tail:List Bool):
    Ticks (TM2.step machine) (costFrom fields 0+1) (input fields tail) (output fields tail):=by
  have h:=runFrom fields tail 0 K (by simp)
  have h0:loaded fields 0=fun _=>[]:=by funext i;simp [loaded]
  rw [h0] at h
  exact ticks_join h (ticks_one rfl)

theorem header_cost (fields:Fin K→List Bool):costFrom fields 0≤4*(wireFrom fields 0).length:=by
  unfold costFrom wireFrom
  generalize pending fields 0=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,FieldParse.wire,List.length_replicate,List.length_cons]
    omega

theorem input_bound (fields:Fin K→List Bool) (tail:List Bool):
    Bounded (input fields tail).stk ((wireFrom fields 0).length+tail.length):=by
  intro k
  cases k <;> simp [input,clean,cfg,owners]

private theorem stmt_support (q:Stmt K):TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support (K:ℕ):∃ S,TM1.Supports (tr (@machine K)) S:=by
  have h:TM2.Supports (@machine K) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩

def ordinaryClock (S:ℕ):ℕ:=let n:=4*S+1;n*(1+2*(2*(S+2*n)+3))
theorem encoded_header_one_tape (fields:Fin K→List Bool) (tail:List Bool):
    ∃ z:TapeCfg (Alphabet K) (Phase K) Register,
      ∃ t≤ordinaryClock ((wireFrom fields 0).length+tail.length),
      TrCfg (output fields tail) z ∧ Ticks (TM1.step (tr machine)) t (packedTape ((wireFrom fields 0).length+tail.length) (input fields tail)) z:=by
  have hb:=input_bound fields tail
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine (encoded_header fields tail) (packedTape_related _ _ hb) _ 2 hb stack_calls
  have h:=header_cost fields
  refine ⟨z,t,ht.trans ?_,hr,hs⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul (by omega) (by omega)
end SharpSparseBases.Algorithm.Binary.RawHeader
