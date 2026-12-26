module
public import SharpSparseBases.AlgorithmMachineRepeatWeightField
public import SharpSparseBases.AlgorithmMachineWeightScan
import Mathlib.Tactic

/-! Physical repeated auxiliary per-label cost wire. Axes are visited
last to first, and each copied, framed word is prepended, so the final
order is literal row→middle→last. The row uses the unit word (integer
cost one), all other axes use the computed W. Counts and both words
are retained throughout. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCostWire
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (h:ℕ) | axis (i:Fin h) | unit | weight | out | temp (k:RepeatWeightField.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | axis (i:Fin h) (q:RepeatWeightField.Phase) | done
deriving DecidableEq,Repr,Fintype
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def wordAt (i:Fin h) (unit weight:List Bool):List Bool:=if i.val=0 then unit else weight
def slot (i:Fin h):RepeatWeightField.Bank→Bank h
  | .count=>.axis i | .word=>if i.val=0 then .unit else .weight | .out=>.out | k=>.temp k
def back :Bank h→RepeatWeightField.Bank
  | .axis _=>.count | .unit | .weight=>.word | .out=>.out | .temp k=>k
theorem slot_inverse (i:Fin h):Function.LeftInverse back (slot i):=by
  intro k
  cases k <;> first | rfl | (by_cases he:i.val=0 <;> simp [slot,back,he])
def layout (i:Fin h):Layout RepeatWeightField.Alphabet (Alphabet h):=
  ⟨⟨slot i,(slot_inverse i).injective⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (h n:ℕ):Phase h:=if hn:0<n∧n≤h then .axis ⟨n-1,by omega⟩ .next else .done
def machine :Phase h→Stmt h
  | .axis i q=>relocate (layout i) (Phase.axis i) (fun _=>phaseAt h i.val) (RepeatWeightField.machine q)
  | .done=>.halt
def owners (sizes:Fin h→ℕ) (unit weight out:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (sizes i) true | .unit=>unit | .weight=>weight | .out=>out | .temp _=>[]
def cfg (p:Option (Phase h)) (sizes:Fin h→ℕ) (unit weight out:List Bool):Cfg h:=⟨p,none,owners sizes unit weight out⟩

set_option linter.unusedSimpArgs false in
theorem axisRun (i:Fin h) (sizes:Fin h→ℕ) (unit weight out:List Bool):
    Ticks (TM2.step machine) (RepeatWeightField.price (sizes i) (wordAt i unit weight).length)
      (cfg (some (.axis i .next)) sizes unit weight out)
      (cfg (some (phaseAt h i.val)) sizes unit weight (RepeatWeightField.repeated (sizes i) (wordAt i unit weight)++out)):=by
  have hr:=RepeatWeightField.encoded (sizes i) (wordAt i unit weight) out
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (layout i) (Phase.axis i) (fun _=>phaseAt h i.val)
    RepeatWeightField.machine machine (fun _=>rfl) hr (b:=cfg (some (.axis i .next)) sizes unit weight out)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | rfl |
      (by_cases he:i.val=0 <;> simp [cfg,layout,slot,owners,wordAt,he,RepeatWeightField.clean,RepeatWeightField.cfg,RepeatWeightField.owners]))
  let target:=owners sizes unit weight (RepeatWeightField.repeated (sizes i) (wordAt i unit weight)++out)
  have htarget:project (layout i) target=(RepeatWeightField.clean none none (List.replicate (sizes i) true) []
      (wordAt i unit weight) (RepeatWeightField.repeated (sizes i) (wordAt i unit weight)++out)).stk:=by
    funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | rfl |
      (by_cases he:i.val=0 <;> simp [target,layout,slot,owners,wordAt,he,RepeatWeightField.clean,RepeatWeightField.cfg,RepeatWeightField.owners])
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

def fields (sizes:Fin h→ℕ) (unit weight:List Bool):List (List Bool):=
  List.ofFn fun i=>RepeatWeightField.repeated (sizes i) (wordAt i unit weight)
def prices (sizes:Fin h→ℕ) (unit weight:List Bool):List ℕ:=
  List.ofFn fun i=>RepeatWeightField.price (sizes i) (wordAt i unit weight).length

theorem runFrom (sizes:Fin h→ℕ) (unit weight out:List Bool) (n:ℕ) (hn:n≤h):
    Ticks (TM2.step machine) ((prices sizes unit weight).take n).sum
      (cfg (some (phaseAt h n)) sizes unit weight out)
      (cfg (some .done) sizes unit weight (((fields sizes unit weight).take n).flatten++out)):=by
  induction n generalizing out with
  | zero=>simp [phaseAt];exact Ticks.nil _
  | succ n ih=>
    have hlt:n<h:=by omega
    have hpos:0<n+1∧n+1≤h:=⟨by omega,hn⟩
    have h1:=axisRun ⟨n,hlt⟩ sizes unit weight out
    have h2:=ih (RepeatWeightField.repeated (sizes ⟨n,hlt⟩) (wordAt ⟨n,hlt⟩ unit weight)++out) (by omega)
    have H:=ticks_join h1 h2
    have hp:(prices sizes unit weight).take (n+1)=(prices sizes unit weight).take n++[RepeatWeightField.price
      (sizes ⟨n,hlt⟩) (wordAt ⟨n,hlt⟩ unit weight).length]:=by
      rw [List.take_succ_eq_append_getElem (by simp [prices,hlt])]
      simp [prices]
    have hf:(fields sizes unit weight).take (n+1)=(fields sizes unit weight).take n++[
      RepeatWeightField.repeated (sizes ⟨n,hlt⟩) (wordAt ⟨n,hlt⟩ unit weight)]:=by
      rw [List.take_succ_eq_append_getElem (by simp [fields,hlt])]
      simp [fields]
    rw [phaseAt,dite_eq_left hpos,hp,hf,List.sum_append,List.sum_singleton,List.flatten_append,List.flatten_singleton,List.append_assoc]
    simp only [Nat.add_sub_cancel]
    simpa only [Nat.add_comm] using H

def input (sizes:Fin h→ℕ) (unit weight:List Bool):Cfg h:=cfg (some (phaseAt h h)) sizes unit weight []
def output (sizes:Fin h→ℕ) (unit weight:List Bool):Cfg h:=cfg none sizes unit weight (fields sizes unit weight).flatten
def price (sizes:Fin h→ℕ) (unit weight:List Bool):ℕ:=(prices sizes unit weight).sum+1

theorem encoded (sizes:Fin h→ℕ) (unit weight:List Bool):
    Ticks (TM2.step machine) (price sizes unit weight) (input sizes unit weight) (output sizes unit weight):=by
  have hr:=runFrom sizes unit weight [] h (by rfl)
  have hp:(prices sizes unit weight).take h=prices sizes unit weight:=List.take_of_length_le (by simp [prices])
  have hf:(fields sizes unit weight).take h=fields sizes unit weight:=List.take_of_length_le (by simp [fields])
  rw [hp,hf,List.append_nil] at hr
  have hlast:Ticks (TM2.step machine) 1 (cfg (some .done) sizes unit weight (fields sizes unit weight).flatten) (output sizes unit weight):=ticks_one rfl
  exact ticks_join hr hlast

def valueAt (i:Fin h) (W:ℕ):ℕ:=if i.val=0 then 1 else W
def costs (sizes:Fin h→ℕ) (W:ℕ):List ℕ:=(List.ofFn fun i=>List.replicate (sizes i) (valueAt i W)).flatten
theorem wordAt_bits (w W:ℕ) (i:Fin h):wordAt i (bits w 1) (bits w W)=bits w (valueAt i W):=by
  by_cases he:i.val=0 <;> simp [wordAt,valueAt,he]
theorem actual_wire (sizes:Fin h→ℕ) (w W:ℕ):
    (fields sizes (bits w 1) (bits w W)).flatten=WeightScan.rawWeights w (costs sizes W):=by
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
  simp [wordAt_bits,List.flatMap_replicate]

theorem encoded_bits (sizes:Fin h→ℕ) (w W:ℕ):
    Ticks (TM2.step machine) (price sizes (bits w 1) (bits w W)) (input sizes (bits w 1) (bits w W))
      (cfg none sizes (bits w 1) (bits w W) (WeightScan.rawWeights w (costs sizes W))):=by
  have hr:=encoded sizes (bits w 1) (bits w W)
  simpa [output,actual_wire] using hr


theorem price_bits (sizes:Fin h→ℕ) (w W:ℕ):
    price sizes (bits w 1) (bits w W)=(List.ofFn sizes).sum*(6*w+11)+3*h+1:=by
  have he:prices sizes (bits w 1) (bits w W)=
      (List.ofFn sizes).map (fun n=>n*(6*w+11)+3):=by
    rw [List.map_ofFn]
    unfold prices
    apply congrArg List.ofFn
    funext i
    simp [wordAt_bits,bits_length,RepeatWeightField.price]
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
end SharpSparseBases.Algorithm.Binary.AuxiliaryCostWire
