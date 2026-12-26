module
public import SharpSparseBases.AlgorithmMachineDenseLookupAt
import Mathlib.Tactic
/-! Two genuine dense-class cell lookups at distinct rows but the same
fixed middle tuple and last-coordinate digit. Each chosen row is a
physical unary owner, aliased in finite control while all other digits
and the dense F table are preserved; true intersection consumes the two
actual lookup bits. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCellPair
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | child (b:LocalAddressLookup.Bank K) | row (b:Bool) | bit (b:Bool) | count
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | lookup (p:Bool) (q:LocalAddressLookup.Phase K) | join | second (x:Bool) | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register

def slot {K:ℕ} (axis:Fin K) (b:Bool):LocalAddressLookup.Bank K→Bank K
  | .addr (.digit i)=>if i=axis then .row b else .child (.addr (.digit i))
  | .out=>.bit b
  | k=>.child k
def unslot {K:ℕ} (axis:Fin K):Bank K→LocalAddressLookup.Bank K
  | .child k=>k | .row _=>.addr (.digit axis) | .bit _=>.out | .count=>.data
theorem slot_inj {K:ℕ} (axis:Fin K) (b:Bool):Function.Injective (slot axis b):=by
  apply Function.LeftInverse.injective (g:=unslot axis)
  intro x
  cases x with
  | addr k=>cases k with
    | digit j=>by_cases h:j=axis <;> simp [slot,unslot,h]
    | _=>rfl
  | _=>rfl
def layout {K:ℕ} (axis:Fin K) (b:Bool):Layout (@LocalAddressLookup.Alphabet K) (@Alphabet K):=
  ⟨⟨slot axis b,slot_inj axis b⟩,fun _=>Equiv.refl Bool⟩
def start {K:ℕ} (i:Fin K) (b:Bool):Phase K:=.lookup b (.address (.run i false .outer))
def finish {K:ℕ} (i:Fin K) (b:Bool) (_:Register):Phase K:=if b then .join else start i true
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ} (axis:Fin K) (i:Fin K):Phase K→Stmt K
  | .lookup b q=>relocate (layout axis b) (Phase.lookup b) (finish i b) (LocalAddressLookup.machine q)
  | .join=>.pop (.bit false) (fun _ b=>b) (.goto fun b=>.second (b.getD false))
  | .second x=>.pop (.bit true) (fun _ b=>b) (.branch (fun b=>x&&b.getD false)
      (.push .count (fun _=>true) (go .done)) (go .done))
  | .done=>.halt
def owners {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool)
    (bits:Bool→List Bool) (count:ℕ):Bank K→List Bool
  | .row b=>LocalAddressChain.tokens (row b)
  | .bit b=>bits b
  | .count=>List.replicate count true
  | .child (.addr (.digit i))=>if i=axis then [] else LocalAddressChain.tokens (digit i)
  | .child b=>LocalAddressLookup.owners false 0 rad digit data [] [] b
def cfg {K:ℕ} (axis:Fin K) (p:Option (Phase K)) (v:Register) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (bits:Bool→List Bool) (count:ℕ):Cfg K:=
  ⟨p,v,owners axis rad digit row data bits count⟩

theorem stack_calls {K:ℕ} (axis i:Fin K) (p:Phase K):stackCalls (machine axis i p)≤4:=by
  cases p with
  | lookup b p=>rw [machine,relocate_calls];exact LocalAddressLookup.stack_calls p
  | join=>simp [machine,stackCalls]
  | second b=>cases b <;> simp [machine,stackCalls,go]
  | done=>simp [machine,stackCalls]

def queryDigits {K:ℕ} (axis:Fin K) (digit:Fin K→ℕ) (row:Bool→ℕ) (b:Bool):Fin K→ℕ:=
  Function.update digit axis (row b)

theorem frame_project {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (bits:Bool→List Bool) (count:ℕ) (b side:Bool):
    project (layout axis b) (owners axis rad digit row data bits count)=
      LocalAddressLookup.owners side 0 rad (queryDigits axis digit row b) data [] (bits b):=by
  funext k
  change List.map id _ = _
  rw [List.map_id]
  cases k with
  | addr k=>cases k with
    | digit j=>by_cases h:j=axis <;> simp [layout,slot,owners,LocalAddressLookup.owners,LocalAddressChain.owners,queryDigits,Function.update,h]
    | acc c=>simp [layout,slot,owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens]
    | _=>rfl
  | _=>rfl

theorem bit_frame {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (bits:Bool→List Bool) (count:ℕ) (b:Bool) (value:List Bool) (j:Bank K)
    (hj:∀k,j≠(layout axis b).slot k):
    owners axis rad digit row data (Function.update bits b value) count j=
      owners axis rad digit row data bits count j:=by
  cases j with
  | bit c=>
    have hn:c≠b:=by intro he;subst c;exact hj .out rfl
    simp [owners,Function.update,hn]
  | child k=>cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  | _=>rfl


def valueAt {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool) (b:Bool):Bool:=
  data[LocalDense.address (List.ofFn rad) (List.ofFn (queryDigits axis digit row b))]?.getD false
def lookupClock {K:ℕ} (axis i:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (b:Bool):ℕ:=
  let x:=queryDigits axis digit row b
  LocalAddressChain.priceFrom i 0 rad x+2*LocalDense.address (List.ofFn rad) (List.ofFn x)+11

theorem lookupRun {K:ℕ} (axis:Fin K) (hK:0<K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (bits:Bool→List Bool) (count:ℕ) (b:Bool) (hb:bits b=[])
    (h: data[LocalDense.address (List.ofFn rad) (List.ofFn (queryDigits axis digit row b))]?.isSome):
    let i:Fin K:=⟨0,hK⟩
    Ticks (TM2.step (machine axis i)) (lookupClock axis i rad digit row b)
      (cfg axis (some (start i b)) none rad digit row data bits count)
      (cfg axis (some (finish i b none)) none rad digit row data
        (Function.update bits b [valueAt axis rad digit row data b]) count):=by
  intro i
  let x:=queryDigits axis digit row b
  let bit:=valueAt axis rad digit row data b
  have hv:data[LocalDense.address (List.ofFn rad) (List.ofFn x)]?=some bit:=by
    unfold bit valueAt x
    generalize he:data[LocalDense.address (List.ofFn rad) (List.ofFn (queryDigits axis digit row b))]?=q at *
    cases q <;> simp_all
  have hc:=LocalAddressLookup.encoded_lookup_at hK rad x data bit hv
  have ha:Related (layout axis b) (Phase.lookup b) (finish i b)
    (LocalAddressLookup.cfg (some (.address (.run i false .outer))) none false 0 rad x data [] [])
    (cfg axis (some (start i b)) none rad digit row data bits count):=by
      refine ⟨rfl,rfl,?_⟩
      rw [show (cfg axis (some (start i b)) none rad digit row data bits count).stk=owners axis rad digit row data bits count from rfl,
        frame_project axis rad digit row data bits count b false,hb]
      rfl
  obtain ⟨t,ht,he,hf⟩:=halt_to_next (layout axis b) (Phase.lookup b) (finish i b)
    LocalAddressLookup.machine (machine axis i) (fun _=>rfl) hc ha
  have hout:project (layout axis b) (owners axis rad digit row data (Function.update bits b [bit]) count)=
    LocalAddressLookup.owners (LocalAddressChain.ownerFrom i false) 0 rad x data [] [bit]:=by
      rw [frame_project,Function.update_self]
  have H:t=owners axis rad digit row data (Function.update bits b [bit]) count:=by
    funext j
    by_cases hj:∃k,j=(layout axis b).slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hout k
      change List.map id _ = _ at e1 e2
      rw [List.map_id] at e1 e2
      exact e1.trans e2.symm
    · have hframe:∀k,j≠(layout axis b).slot k:=fun k e=>hj ⟨k,e⟩
      exact (hf j hframe).trans (bit_frame axis rad digit row data bits count b [bit] j hframe).symm
  rw [H] at ht
  exact ht

set_option linter.unusedSimpArgs false in
theorem joinStep {K:ℕ} (axis i:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool) (a b:Bool) (count:ℕ):
    TM2.step (machine axis i) (cfg axis (some .join) none rad digit row data (fun c=>if c then [b] else [a]) count)=
      some (cfg axis (some (.second a)) (some a) rad digit row data (fun c=>if c then [b] else []) count):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k with
  | bit c=>cases c <;> rfl
  | child k=>cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem secondStep {K:ℕ} (axis i:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool) (a b:Bool) (count:ℕ):
    TM2.step (machine axis i) (cfg axis (some (.second a)) (some a) rad digit row data (fun c=>if c then [b] else []) count)=
      some (cfg axis (some .done) (some b) rad digit row data (fun _=>[]) (count+(a&&b).toNat)):=by
  cases a <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update,List.replicate_succ]
  all_goals funext k;cases k with
    | bit c=>cases c <;> rfl
    | child k=>cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
    | _=>rfl

theorem encoded_pair {K:ℕ} (axis:Fin K) (hK:0<K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (count:ℕ)
    (h:∀b,data[LocalDense.address (List.ofFn rad) (List.ofFn (queryDigits axis digit row b))]?.isSome):
    let i:Fin K:=⟨0,hK⟩
    let a:=valueAt axis rad digit row data false
    let b:=valueAt axis rad digit row data true
    Ticks (TM2.step (machine axis i))
      (lookupClock axis i rad digit row false+lookupClock axis i rad digit row true+3)
      (cfg axis (some (start i false)) none rad digit row data (fun _=>[]) count)
      (cfg axis none (some b) rad digit row data (fun _=>[]) (count+(a&&b).toNat)):=by
  intro i a b
  have h1:=lookupRun axis hK rad digit row data (fun _=>[]) count false rfl (h false)
  have h2:=lookupRun axis hK rad digit row data (Function.update (fun _:Bool=>[]) false [a]) count true (by simp) (h true)
  have H:Function.update (Function.update (fun _:Bool=>[]) false [a]) true [b]=(fun c=>if c then [b] else [a]):=by
    funext c;cases c <;> rfl
  rw [H] at h2
  have h3:=ticks_one (joinStep axis i rad digit row data a b count)
  have h4:=ticks_one (secondStep axis i rad digit row data a b count)
  have h5:TM2.step (machine axis i) (cfg axis (some .done) (some b) rad digit row data (fun _=>[]) (count+(a&&b).toNat))=
    some (cfg axis none (some b) rad digit row data (fun _=>[]) (count+(a&&b).toNat)):=rfl
  have Hrun:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)
  convert Hrun using 1

end SharpSparseBases.Algorithm.Binary.PivotCellPair
