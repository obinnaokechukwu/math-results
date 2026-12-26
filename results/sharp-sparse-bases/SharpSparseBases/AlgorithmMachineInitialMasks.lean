module
public import SharpSparseBases.AlgorithmMachineInitialMaskField
import Mathlib.Tactic

/-! Fixed-arity initialization of actual empty box, full residual and
per-axis local enumeration radix tails. Raw unary cardinality owners are
retained. All output mask/radix symbols are explicitly charged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.InitialMasks
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (K:ℕ) | axis (i:Fin K) | targets | saved | mask | residual | radix (i:Fin K) | spare
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | axis (i:Fin K) (q:InitialMaskField.Phase) | target (q:InitialMaskField.Phase) | done
deriving DecidableEq,Repr,Fintype
instance (K:ℕ):Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet (K:ℕ) (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet K) (Phase K) Register
variable {K:ℕ}

def axisSlot (i:Fin K):InitialMaskField.Bank→Bank K
  | .input=>.axis i | .saved=>.saved | .mask=>.mask | .radix=>.radix i
def targetSlot :InitialMaskField.Bank→Bank K
  | .input=>.targets | .saved=>.saved | .mask=>.residual | .radix=>.spare
def axisLayout (i:Fin K):Layout InitialMaskField.Alphabet (Alphabet K):=
  ⟨⟨axisSlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def targetLayout (K:ℕ):Layout InitialMaskField.Alphabet (Alphabet K):=
  ⟨⟨targetSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (K j:ℕ):Phase K:=if hj:j<K then .axis ⟨j,hj⟩ (.read true) else .target (.read true)
def machine :Phase K→Stmt K
  | .axis i q=>relocate (axisLayout i) (Phase.axis i) (fun _=>phaseAt K (i.val+1)) (InitialMaskField.machine false q)
  | .target q=>relocate (targetLayout K) Phase.target (fun _=>.done) (InitialMaskField.machine true q)
  | .done=>.halt

def owners (sizes:Fin K→ℕ) (m:ℕ) (mask residual spare:List Bool) (radix:Fin K→List Bool):Bank K→List Bool
  | .axis i=>List.replicate (sizes i) true | .targets=>List.replicate m true | .saved=>[]
  | .mask=>mask | .residual=>residual | .spare=>spare | .radix i=>radix i
def cfg (p:Option (Phase K)) (sizes:Fin K→ℕ) (m:ℕ) (mask residual spare:List Bool) (radix:Fin K→List Bool):Cfg K:=
  ⟨p,none,owners sizes m mask residual spare radix⟩

theorem axisRun (i:Fin K) (sizes:Fin K→ℕ) (m:ℕ) (mask:List Bool) (radix:Fin K→List Bool) (hr:radix i=[]):
    Ticks (TM2.step machine) (2*sizes i+3)
      (cfg (some (.axis i (.read true))) sizes m mask [] [] radix)
      (cfg (some (phaseAt K (i.val+1))) sizes m (List.replicate (sizes i) false++mask) [] []
        (Function.update radix i (List.replicate (sizes i-1) false))):=by
  have h:=InitialMaskField.encoded false (sizes i) mask
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (axisLayout i) (Phase.axis i) (fun _=>phaseAt K (i.val+1))
    (InitialMaskField.machine false) machine (fun _=>rfl) h
    (b:=cfg (some (.axis i (.read true))) sizes m mask [] [] radix) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | rfl | exact hr)
  have he:s=owners sizes m (List.replicate (sizes i) false++mask) [] []
      (Function.update radix i (List.replicate (sizes i-1) false)):=by
    funext j
    cases j with
    | axis j=>
      by_cases hj:j=i
      · subst j
        have hh:=congrFun hp InitialMaskField.Bank.input
        change List.map id (s (.axis i))=List.replicate (sizes i) true at hh
        rw [List.map_id] at hh;exact hh
      · exact hf _ (fun k hk=>by cases k <;> first | exact hj (Bank.axis.inj hk) | cases hk)
    | radix j=>
      by_cases hj:j=i
      · subst j
        have hh:=congrFun hp InitialMaskField.Bank.radix
        change List.map id (s (.radix i))=List.replicate (sizes i-1) false at hh
        rw [List.map_id] at hh
        simpa [owners,Function.update_self] using hh
      · have hh:=hf (.radix j) (fun k hk=>by cases k <;> first | exact hj (Bank.radix.inj hk) | cases hk)
        simpa [cfg,owners,Function.update_of_ne hj] using hh
    | mask=>
      have hh:=congrFun hp InitialMaskField.Bank.mask
      change List.map id (s .mask)=_ at hh
      rw [List.map_id] at hh;exact hh
    | saved=>
      have hh:=congrFun hp InitialMaskField.Bank.saved
      change List.map id (s .saved)=[] at hh
      rw [List.map_id] at hh;exact hh
    | targets=>exact hf _ (fun k hk=>by cases k <;> cases hk)
    | residual=>exact hf _ (fun k hk=>by cases k <;> cases hk)
    | spare=>exact hf _ (fun k hk=>by cases k <;> cases hk)
  rw [he] at hs
  exact hs

theorem targetRun (sizes:Fin K→ℕ) (m:ℕ) (mask:List Bool) (radix:Fin K→List Bool):
    Ticks (TM2.step machine) (2*m+3)
      (cfg (some (.target (.read true))) sizes m mask [] [] radix)
      (cfg (some .done) sizes m mask (List.replicate m true) (List.replicate (m-1) false) radix):=by
  have h:=InitialMaskField.encoded true m []
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (targetLayout K) Phase.target (fun _=>.done)
    (InitialMaskField.machine true) machine (fun _=>rfl) h
    (b:=cfg (some (.target (.read true))) sizes m mask [] [] radix) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have he:s=owners sizes m mask (List.replicate m true) (List.replicate (m-1) false) radix:=by
    funext j
    cases j with
    | axis i=>exact hf _ (fun k hk=>by cases k <;> cases hk)
    | radix i=>exact hf _ (fun k hk=>by cases k <;> cases hk)
    | mask=>exact hf _ (fun k hk=>by cases k <;> cases hk)
    | targets=>
      have hh:=congrFun hp InitialMaskField.Bank.input
      change List.map id (s .targets)=_ at hh
      rw [List.map_id] at hh;exact hh
    | saved=>
      have hh:=congrFun hp InitialMaskField.Bank.saved
      change List.map id (s .saved)=[] at hh
      rw [List.map_id] at hh;exact hh
    | residual=>
      have hh:=congrFun hp InitialMaskField.Bank.mask
      change List.map id (s .residual)=List.replicate m true++[] at hh
      rw [List.map_id,List.append_nil] at hh;exact hh
    | spare=>
      have hh:=congrFun hp InitialMaskField.Bank.radix
      change List.map id (s .spare)=_ at hh
      rw [List.map_id] at hh;exact hh
  rw [he] at hs
  exact hs

def pending (sizes:Fin K→ℕ) (j:ℕ):List ℕ:=(List.ofFn sizes).drop j
def loaded (sizes:Fin K→ℕ) (j:ℕ) (i:Fin K):List Bool:=if i.val<j then List.replicate (sizes i-1) false else []
def cost (sizes:Fin K→ℕ) (j:ℕ):ℕ:=((pending sizes j).map fun x=>2*x+3).sum
theorem loaded_step (sizes:Fin K→ℕ) (j:ℕ) (hj:j<K):
    Function.update (loaded sizes j) ⟨j,hj⟩ (List.replicate (sizes ⟨j,hj⟩-1) false)=loaded sizes (j+1):=by
  funext i
  by_cases he:i.val=j
  · have hi:i=⟨j,hj⟩:=Fin.ext he
    subst i
    simp [loaded]
  · have hi:i≠⟨j,hj⟩:=fun eq=>he (congrArg Fin.val eq)
    rw [Function.update_of_ne hi]
    have hh:i.val<j↔i.val<j+1:=by omega
    simp [loaded,hh]
theorem pending_step (sizes:Fin K→ℕ) (j:ℕ) (hj:j<K):
    pending sizes j=sizes ⟨j,hj⟩::pending sizes (j+1):=by
  unfold pending
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp

theorem runFrom (sizes:Fin K→ℕ) (m j n:ℕ) (h:j+n=K) (mask:List Bool):
    Ticks (TM2.step machine) (cost sizes j)
      (cfg (some (phaseAt K j)) sizes m mask [] [] (loaded sizes j))
      (cfg (some (.target (.read true))) sizes m (List.replicate (pending sizes j).sum false++mask) [] []
        (fun i=>List.replicate (sizes i-1) false)):=by
  induction n generalizing j mask with
  | zero=>
    have hj:j=K:=by omega
    subst j
    have hp:pending sizes K=[]:=by unfold pending;apply List.drop_eq_nil_of_le;simp
    have hl:loaded sizes K=fun i=>List.replicate (sizes i-1) false:=by funext i;simp [loaded,i.isLt]
    simp [phaseAt,cost,hp,hl]
    exact Ticks.nil _
  | succ n ih=>
    have hj:j<K:=by omega
    have hp:=pending_step sizes j hj
    have h1:=axisRun ⟨j,hj⟩ sizes m mask (loaded sizes j) (by simp [loaded])
    rw [loaded_step sizes j hj] at h1
    have h2:=ih (j+1) (by omega) (List.replicate (sizes ⟨j,hj⟩) false++mask)
    have ht:=ticks_join h1 h2
    rw [phaseAt, dite_eq_left hj, cost, hp]
    simp only [List.map_cons,List.sum_cons]
    rw [show sizes ⟨j,hj⟩+(pending sizes (j+1)).sum=(pending sizes (j+1)).sum+sizes ⟨j,hj⟩ by omega,List.replicate_add,List.append_assoc]
    exact ht

def input (sizes:Fin K→ℕ) (m:ℕ):Cfg K:=cfg (some (phaseAt K 0)) sizes m [] [] [] (fun _=>[])
def output (sizes:Fin K→ℕ) (m:ℕ):Cfg K:=cfg none sizes m (List.replicate (List.ofFn sizes).sum false)
  (List.replicate m true) (List.replicate (m-1) false) (fun i=>List.replicate (sizes i-1) false)

theorem encoded_masks (sizes:Fin K→ℕ) (m:ℕ):
    Ticks (TM2.step machine) (cost sizes 0+(2*m+3)+1) (input sizes m) (output sizes m):=by
  have h1:=runFrom sizes m 0 K (by simp) []
  have h0:loaded sizes 0=fun _=>[]:=by funext i;simp [loaded]
  rw [h0] at h1
  simp only [pending,List.drop_zero,List.append_nil] at h1
  have h2:=targetRun sizes m (List.replicate (List.ofFn sizes).sum false) (fun i=>List.replicate (sizes i-1) false)
  have h3:Ticks (TM2.step machine) 1 (cfg (some .done) sizes m (List.replicate (List.ofFn sizes).sum false)
      (List.replicate m true) (List.replicate (m-1) false) (fun i=>List.replicate (sizes i-1) false)) (output sizes m):=ticks_one rfl
  exact ticks_join (ticks_join h1 h2) h3

theorem cost_eq (sizes:Fin K→ℕ):cost sizes 0=2*(List.ofFn sizes).sum+3*K:=by
  unfold cost pending
  simp only [List.drop_zero]
  have h (xs:List ℕ): (xs.map fun x=>2*x+3).sum=2*xs.sum+3*xs.length:=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [ih,Nat.mul_add];omega
  rw [h,List.length_ofFn]
theorem stack_calls (p:Phase K):stackCalls (machine p)≤4:=by
  cases p with
  | axis i q=>rw [machine,relocate_calls];exact InitialMaskField.stack_calls false q
  | target q=>rw [machine,relocate_calls];exact InitialMaskField.stack_calls true q
  | done=>simp [machine,stackCalls]

def size (sizes:Fin K→ℕ) (m:ℕ):ℕ:=(List.ofFn sizes).sum+m
theorem input_bound (sizes:Fin K→ℕ) (m:ℕ):Bounded (input sizes m).stk (size sizes m):=by
  intro k
  cases k with
  | axis i=>
    have hi:sizes i∈List.ofFn sizes:=List.mem_ofFn.mpr ⟨i,rfl⟩
    have h:=List.le_sum_of_mem hi
    simp [input,cfg,owners,size]
    omega
  | _=>simp [input,cfg,owners,size]
private theorem stmt_support (q:Stmt K):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (K:ℕ):∃ S,TM1.Supports (tr (@machine K)) S:=by
  have h:TM2.Supports (@machine K) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def ordinaryClock (K S:ℕ):ℕ:=let t:=2*S+3*K+4;t*(1+4*(2*(S+4*t)+3))
theorem encoded_masks_one_tape (sizes:Fin K→ℕ) (m:ℕ):
    ∃ z:TapeCfg (Alphabet K) (Phase K) Register,∃ t≤ordinaryClock K (size sizes m),
      TrCfg (output sizes m) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (size sizes m) (input sizes m)) z:=by
  have hb:=input_bound sizes m
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine (encoded_masks sizes m) (packedTape_related _ _ hb) _ 4 hb stack_calls
  have hN:cost sizes 0+(2*m+3)+1≤2*size sizes m+3*K+4:=by rw [cost_eq,size];omega
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hN (by omega)),hr,hs⟩
end SharpSparseBases.Algorithm.Binary.InitialMasks
