module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCostWire
public import SharpSparseBases.AlgorithmMachineClassDenseSource
import Mathlib.Tactic
/-! Paid preparation of the zero-cost class-query static fields.
The input unit and two distinct zero words already physically exist in
the raw auxiliary/rational prep, as do unary axis sizes. Their copies
construct a separate D=1 and the all-zero label cost wire. Actual trial
costs are not replaced or reused as zero data. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawStatic
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (h:ℕ) | axis (i:Fin h) | unit | zeroNum | zeroCount | D | weights |
  copyTemp (k:CopyWord.Bank) | costTemp (k:AuxiliaryCostWire.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | copy (q:CopyWord.Phase) | weights (q:AuxiliaryCostWire.Phase h) | done
deriving DecidableEq,Repr,Fintype
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def copySlot:CopyWord.Bank→Bank h
  | .source=>.unit | .reverseCopy=>.D | k=>.copyTemp k
def copyLayout (h:ℕ):Layout CopyWord.Alphabet (Alphabet h):=
  ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def weightsSlot:AuxiliaryCostWire.Bank h→Bank h
  | .axis i=>.axis i | .unit=>.zeroNum | .weight=>.zeroCount | .out=>.weights | k=>.costTemp k
def weightsBack:Bank h→AuxiliaryCostWire.Bank h
  | .axis i=>.axis i | .zeroNum=>.unit | .zeroCount=>.weight | .weights=>.out | .costTemp k=>k | _=>.out
theorem weights_inverse:Function.LeftInverse (weightsBack (h:=h)) weightsSlot:=by intro k;cases k <;> rfl
def weightsLayout (h:ℕ):Layout (AuxiliaryCostWire.Alphabet h) (Alphabet h):=
  ⟨⟨weightsSlot,weights_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase h→Stmt h
  | .copy q=>relocate (copyLayout h) Phase.copy (fun _=>.weights (AuxiliaryCostWire.phaseAt h h)) (CopyWord.machine q)
  | .weights q=>relocate (weightsLayout h) Phase.weights (fun _=>.done) (AuxiliaryCostWire.machine q)
  | .done=>.halt
def owners (sizes:Fin h→ℕ) (w:ℕ) (den weights:List Bool):Bank h→List Bool
  | .axis i=>List.replicate (sizes i) true | .unit=>bits w 1 | .zeroNum | .zeroCount=>bits w 0
  | .D=>den | .weights=>weights | _=>[]
def cfg (p:Option (Phase h)) (sizes:Fin h→ℕ) (w:ℕ) (den weights:List Bool):Cfg h:=⟨p,none,owners sizes w den weights⟩
def input (sizes:Fin h→ℕ) (w:ℕ):Cfg h:=cfg (some (.copy (.read true))) sizes w [] []
def output (sizes:Fin h→ℕ) (w:ℕ):Cfg h:=
  cfg none sizes w (bits w 1).reverse (WeightScan.rawWeights w (CellClassify.zeroWeights (List.ofFn sizes).sum))
theorem zero_fields (sizes:Fin h→ℕ) (w:ℕ):
    (AuxiliaryCostWire.fields sizes (bits w 0) (bits w 0)).flatten=
      WeightScan.rawWeights w (CellClassify.zeroWeights (List.ofFn sizes).sum):=by
  have hword (i:Fin h):AuxiliaryCostWire.wordAt i (bits w 0) (bits w 0)=bits w 0:=by unfold AuxiliaryCostWire.wordAt;split <;> rfl
  unfold AuxiliaryCostWire.fields WeightScan.rawWeights CellClassify.zeroWeights
  have H (l:List ℕ):
      (l.map (fun n=>RepeatWeightField.repeated n (bits w 0))).flatten=
        (List.replicate l.sum 0).flatMap (fun n=>FieldParse.wire (bits w n)):=by
    induction l with
    | nil=>rfl
    | cons n l ih=>
      rw [List.map_cons,List.flatten_cons,List.sum_cons,List.replicate_add,List.flatMap_append,←ih]
      congr 1
      simp [RepeatWeightField.repeated,List.flatMap_replicate]
  rw [show (List.ofFn fun i=>RepeatWeightField.repeated (sizes i) (AuxiliaryCostWire.wordAt i (bits w 0) (bits w 0)))=
    (List.ofFn sizes).map (fun n=>RepeatWeightField.repeated n (bits w 0)) by rw [List.map_ofFn];simp only [hword];rfl]
  exact H _
theorem liftExact {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) (Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register) (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) P Register} {r:Register} {u:K→List Bool}
    (run:Ticks (TM2.step child) n a ⟨none,r,u⟩)
    {s t:Bank h→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩)
    (hp:project e t=u) (hf:∀ j,(∀ k,j≠e.slot k)→t j=s j):
    Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish r),r,t⟩ := by
  obtain ⟨v,hv,hproj,hframe⟩:=halt_to_next e tag finish child machine hcode run hs
  have he:v=t:=by
    funext j
    by_cases hslot:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hslot
      have hh:List.map (e.symbols k).symm (v (e.slot k))=List.map (e.symbols k).symm (t (e.slot k)):=
        (congrFun hproj k).trans (congrFun hp k).symm
      have hm:=congrArg (List.map (e.symbols k)) hh
      simpa [List.map_map,Function.comp_def] using hm
    · have hn:∀k,j≠e.slot k:=fun k hk=>hslot ⟨k,hk⟩
      exact (hframe j hn).trans (hf j hn).symm
  rw [he] at hv
  exact hv


def price (sizes:Fin h→ℕ) (w:ℕ):ℕ:=(2*w+3)+AuxiliaryCostWire.price sizes (bits w 0) (bits w 0)+1
theorem encoded (sizes:Fin h→ℕ) (w:ℕ):
    Ticks (TM2.step machine) (price sizes w) (input sizes w) (output sizes w):=by
  have hcopy:=CopyWord.encoded_reverse_copy (bits w 1) none
  rw [bits_length] at hcopy
  have h1:Ticks (TM2.step machine) (2*w+3) (input sizes w)
      (cfg (some (.weights (AuxiliaryCostWire.phaseAt h h))) sizes w (bits w 1).reverse []):=by
    apply liftExact (copyLayout h) Phase.copy (fun _=>.weights (AuxiliaryCostWire.phaseAt h h)) CopyWord.machine (fun _=>rfl) hcopy
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · intro j hj;cases j with | D=>exact False.elim (hj .reverseCopy rfl) | _=>rfl
  have h2:Ticks (TM2.step machine) (AuxiliaryCostWire.price sizes (bits w 0) (bits w 0))
      (cfg (some (.weights (AuxiliaryCostWire.phaseAt h h))) sizes w (bits w 1).reverse [])
      (cfg (some .done) sizes w (bits w 1).reverse (WeightScan.rawWeights w (CellClassify.zeroWeights (List.ofFn sizes).sum))):=by
    apply liftExact (weightsLayout h) Phase.weights (fun _=>.done) AuxiliaryCostWire.machine (fun _=>rfl)
      (AuxiliaryCostWire.encoded sizes (bits w 0) (bits w 0))
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
    · funext k;change List.map id _=_;rw [List.map_id];cases k with | out=>exact (zero_fields sizes w).symm | _=>rfl
    · intro j hj;cases j with | weights=>exact False.elim (hj .out rfl) | _=>rfl
  have h3:Ticks (TM2.step machine) 1
      (cfg (some .done) sizes w (bits w 1).reverse (WeightScan.rawWeights w (CellClassify.zeroWeights (List.ofFn sizes).sum)))
      (output sizes w):=ticks_one rfl
  exact ticks_join (ticks_join h1 h2) h3
theorem price_eq (sizes:Fin h→ℕ) (w:ℕ):
    price sizes w=(2*w+3)+(List.ofFn sizes).sum*(6*w+11)+3*h+2:=by
  have H (i:Fin h):AuxiliaryCostWire.wordAt i (bits w 0) (bits w 0)=bits w 0:=by unfold AuxiliaryCostWire.wordAt;split <;> rfl
  have he:AuxiliaryCostWire.prices sizes (bits w 0) (bits w 0)=
      (List.ofFn sizes).map (fun n=>n*(6*w+11)+3):=by
    rw [List.map_ofFn]
    unfold AuxiliaryCostWire.prices
    apply congrArg List.ofFn
    funext i
    simp [H,bits_length,RepeatWeightField.price]
  have hs (xs:List ℕ): (xs.map (fun n=>n*(6*w+11)+3)).sum=xs.sum*(6*w+11)+3*xs.length:=by
    induction xs with
    | nil=>simp
    | cons a as ih=>simp [ih,Nat.add_mul];omega
  unfold price AuxiliaryCostWire.price
  rw [he,hs,List.length_ofFn];omega
theorem stack_calls (p:Phase h):stackCalls (machine p)≤3:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | weights q=>rw [machine,relocate_calls];exact AuxiliaryCostWire.stack_calls q
  | done=>simp [machine,stackCalls]
end SharpSparseBases.Algorithm.Binary.ClassRawStatic
