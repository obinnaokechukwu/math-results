module
public import SharpSparseBases.AlgorithmMachineRepeatWeightField
public import SharpSparseBases.AlgorithmMachineWeightScan
import Mathlib.Tactic

/-! Paid per-label expansion of arbitrary cleared axis weights in source axis order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisClearedCostWire
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (h:ℕ) | axis (i:Fin h) | weight (i:Fin h) | out | temp (k:RepeatWeightField.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | axis (i:Fin h) (q:RepeatWeightField.Phase) | done
deriving DecidableEq,Repr,Fintype
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def slot (i:Fin h):RepeatWeightField.Bank→Bank h
  | .count=>.axis i | .word=>.weight i | .out=>.out | k=>.temp k
def back :Bank h→RepeatWeightField.Bank
  | .axis _=>.count | .weight _=>.word | .out=>.out | .temp k=>k
theorem slot_inverse (i:Fin h):Function.LeftInverse back (slot i):=by
  intro k
  cases k <;> rfl
def layout (i:Fin h):Layout RepeatWeightField.Alphabet (Alphabet h):=
  ⟨⟨slot i,(slot_inverse i).injective⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (h n:ℕ):Phase h:=if hn:0<n∧n≤h then .axis ⟨n-1,by omega⟩ .next else .done
def machine :Phase h→Stmt h
  | .axis i q=>relocate (layout i) (Phase.axis i) (fun _=>phaseAt h i.val) (RepeatWeightField.machine q)
  | .done=>.halt
def owners (sizes:Fin h→ℕ) (weights:Fin h→List Bool) (out:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (sizes i) true | .weight i=>weights i | .out=>out | .temp _=>[]
def cfg (p:Option (Phase h)) (sizes:Fin h→ℕ) (weights:Fin h→List Bool) (out:List Bool):Cfg h:=⟨p,none,owners sizes weights out⟩

theorem axisRun (i:Fin h) (sizes:Fin h→ℕ) (weights:Fin h→List Bool) (out:List Bool):
    Ticks (TM2.step machine) (RepeatWeightField.price (sizes i) (weights i).length)
      (cfg (some (.axis i .next)) sizes weights out)
      (cfg (some (phaseAt h i.val)) sizes weights (RepeatWeightField.repeated (sizes i) (weights i)++out)):=by
  have hr:=RepeatWeightField.encoded (sizes i) (weights i) out
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (layout i) (Phase.axis i) (fun _=>phaseAt h i.val)
    RepeatWeightField.machine machine (fun _=>rfl) hr (b:=cfg (some (.axis i .next)) sizes weights out)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  let target:=owners sizes weights (RepeatWeightField.repeated (sizes i) (weights i)++out)
  have htarget:project (layout i) target=(RepeatWeightField.clean none none (List.replicate (sizes i) true) []
      (weights i) (RepeatWeightField.repeated (sizes i) (weights i)++out)).stk:=by
    funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  have he:s=target:=by
    funext j
    by_cases he:∃k,j=(layout i).slot k
    · obtain ⟨k,rfl⟩:=he
      have hh:List.map id (s ((layout i).slot k))=List.map id (target ((layout i).slot k)):=
        (congrFun hp k).trans (congrFun htarget k).symm
      simpa only [List.map_id] using hh
    · have h0:=hf j (fun k hk=>he ⟨k,hk⟩)
      cases j with
      | out=>exact False.elim (he ⟨.out,rfl⟩)
      | _=>exact h0
  rw [he] at hs
  exact hs

def fields (sizes:Fin h→ℕ) (weights:Fin h→List Bool):List (List Bool):=
  List.ofFn fun i=>RepeatWeightField.repeated (sizes i) (weights i)
def prices (sizes:Fin h→ℕ) (weights:Fin h→List Bool):List ℕ:=
  List.ofFn fun i=>RepeatWeightField.price (sizes i) (weights i).length

theorem runFrom (sizes:Fin h→ℕ) (weights:Fin h→List Bool) (out:List Bool) (n:ℕ) (hn:n≤h):
    Ticks (TM2.step machine) ((prices sizes weights).take n).sum
      (cfg (some (phaseAt h n)) sizes weights out)
      (cfg (some .done) sizes weights (((fields sizes weights).take n).flatten++out)):=by
  induction n generalizing out with
  | zero=>simp [phaseAt];exact Ticks.nil _
  | succ n ih=>
    have hlt:n<h:=by omega
    have hpos:0<n+1∧n+1≤h:=⟨by omega,hn⟩
    have h1:=axisRun ⟨n,hlt⟩ sizes weights out
    have h2:=ih (RepeatWeightField.repeated (sizes ⟨n,hlt⟩) (weights ⟨n,hlt⟩)++out) (by omega)
    have H:=ticks_join h1 h2
    have hp:(prices sizes weights).take (n+1)=(prices sizes weights).take n++[RepeatWeightField.price
      (sizes ⟨n,hlt⟩) (weights ⟨n,hlt⟩).length]:=by
      rw [List.take_succ_eq_append_getElem (by simp [prices,hlt])]
      simp [prices]
    have hf:(fields sizes weights).take (n+1)=(fields sizes weights).take n++[
      RepeatWeightField.repeated (sizes ⟨n,hlt⟩) (weights ⟨n,hlt⟩)]:=by
      rw [List.take_succ_eq_append_getElem (by simp [fields,hlt])]
      simp [fields]
    rw [phaseAt,dite_eq_left hpos,hp,hf,List.sum_append,List.sum_singleton,List.flatten_append,List.flatten_singleton,List.append_assoc]
    simp only [Nat.add_sub_cancel]
    simpa only [Nat.add_comm] using H

def input (sizes:Fin h→ℕ) (weights:Fin h→List Bool):Cfg h:=cfg (some (phaseAt h h)) sizes weights []
def output (sizes:Fin h→ℕ) (weights:Fin h→List Bool):Cfg h:=cfg none sizes weights (fields sizes weights).flatten
def price (sizes:Fin h→ℕ) (weights:Fin h→List Bool):ℕ:=(prices sizes weights).sum+1

theorem encoded (sizes:Fin h→ℕ) (weights:Fin h→List Bool):
    Ticks (TM2.step machine) (price sizes weights) (input sizes weights) (output sizes weights):=by
  have hr:=runFrom sizes weights [] h (by rfl)
  have hp:(prices sizes weights).take h=prices sizes weights:=List.take_of_length_le (by simp [prices])
  have hf:(fields sizes weights).take h=fields sizes weights:=List.take_of_length_le (by simp [fields])
  rw [hp,hf,List.append_nil] at hr
  have hlast:Ticks (TM2.step machine) 1 (cfg (some .done) sizes weights (fields sizes weights).flatten) (output sizes weights):=ticks_one rfl
  exact ticks_join hr hlast

def costs (sizes:Fin h→ℕ) (values:Fin h→ℕ):List ℕ:=(List.ofFn fun i=>List.replicate (sizes i) (values i)).flatten
theorem actual_wire (sizes:Fin h→ℕ) (w:ℕ) (values:Fin h→ℕ):
    (fields sizes (fun i=>bits w (values i))).flatten=WeightScan.rawWeights w (costs sizes values):=by
  unfold fields WeightScan.rawWeights costs RepeatWeightField.repeated
  have he (L:List (List ℕ)):
      L.flatten.flatMap (fun x=>FieldParse.wire (bits w x))=
        (L.map fun l=>l.flatMap (fun x=>FieldParse.wire (bits w x))).flatten:=by
    induction L with
    | nil=>rfl
    | cons a as ih=>simp [List.flatten_cons,List.flatMap_append,ih]
  rw [he,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp [List.flatMap_replicate]

theorem encoded_bits (sizes:Fin h→ℕ) (w:ℕ) (values:Fin h→ℕ):
    Ticks (TM2.step machine) (price sizes (fun i=>bits w (values i))) (input sizes (fun i=>bits w (values i)))
      (cfg none sizes (fun i=>bits w (values i)) (WeightScan.rawWeights w (costs sizes values))):=by
  have hr:=encoded sizes (fun i=>bits w (values i))
  simpa [output,actual_wire] using hr


theorem price_bits (sizes:Fin h→ℕ) (w:ℕ) (values:Fin h→ℕ):
    price sizes (fun i=>bits w (values i))=(List.ofFn sizes).sum*(6*w+11)+3*h+1:=by
  have he:prices sizes (fun i=>bits w (values i))=
      (List.ofFn sizes).map (fun n=>n*(6*w+11)+3):=by
    rw [List.map_ofFn]
    unfold prices
    apply congrArg List.ofFn
    funext i
    simp [bits_length,RepeatWeightField.price]
  have hs (xs:List ℕ): (xs.map (fun n=>n*(6*w+11)+3)).sum=
      xs.sum*(6*w+11)+3*xs.length:=by
    induction xs with
    | nil=>simp
    | cons a as ih=>simp [ih,Nat.add_mul];omega
  rw [price,he,hs,List.length_ofFn]
theorem stack_calls (p:Phase h):stackCalls (machine p)≤3:=by
  cases p with
  | axis i q=>rw [machine,relocate_calls];exact RepeatWeightField.stack_calls q
  | done=>simp [machine,stackCalls]
end SharpSparseBases.Algorithm.Binary.AxisClearedCostWire
