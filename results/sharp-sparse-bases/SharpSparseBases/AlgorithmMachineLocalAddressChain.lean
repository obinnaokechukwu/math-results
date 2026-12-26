module
public import SharpSparseBases.AlgorithmMachineLocalUnaryAddress
public import SharpSparseBases.AlgorithmMachineLocalDense
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAddressChain
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker
abbrev Child:=LocalUnaryAddress.Bank
inductive Bank (K:ℕ) | acc (b:Bool) | radix (i:Fin K) | digit (i:Fin K) | scratch
deriving DecidableEq, Fintype, Repr
inductive Phase (K:ℕ)
  | run (i:Fin K) (b:Bool) (q:LocalUnaryAddress.Phase)
  | bound (i:Fin K) (b:Bool)
  | done (b:Bool)
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet (K:=K)) (Phase K) Reg
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet (K:=K)) (Phase K) Reg

def slot {K:ℕ} (i:Fin K) (b:Bool):Child→Bank K
  | .prefix=>.acc b | .output=>.acc (!b) | .radix=>.radix i
  | .digit=>.digit i | .scratch=>.scratch

theorem slot_inj {K:ℕ} (i:Fin K) (b:Bool):Function.Injective (slot i b):=by
  intro x y h
  cases b <;> cases x <;> cases y <;> simp_all [slot]

def layout {K:ℕ} (i:Fin K) (b:Bool):Layout LocalUnaryAddress.Alphabet (Alphabet (K:=K)) where
  slot:=⟨slot i b,slot_inj i b⟩
  symbols:=fun _=>Equiv.refl Bool

def machine {K:ℕ}:Phase K→Stmt K
  | .run i b q=>relocate (layout i b) (.run i b) (fun _=>.bound i b) (LocalUnaryAddress.machine q)
  | .bound i b=>.goto fun _=>if h:i.val+1<K then .run ⟨i.val+1,h⟩ (!b) .outer else .done (!b)
  | .done _=>.halt

abbrev tokens:=LocalUnaryAddress.tokens

def owners {K:ℕ} (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ):Bank K→List Bool
  | .acc c=>if c=b then tokens p else []
  | .radix i=>tokens (rad i)
  | .digit i=>tokens (digit i)
  | .scratch=>[]

def cfg {K:ℕ} (q:Phase K) (v:Reg) (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ):Cfg K:=
  ⟨some q,v,owners b p rad digit⟩

theorem stack_calls {K:ℕ} (q:Phase K):stackCalls (machine q)≤3:=by
  cases q with
  | run i b q=>simp only [machine,relocate_calls];exact LocalUnaryAddress.stack_calls q
  | bound=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]

theorem one_stage {K:ℕ} (i:Fin K) (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ) (v:Reg):
    Ticks (TM2.step machine) (p*(2*rad i+3)+2*digit i+4)
      (cfg (.run i b .outer) v b p rad digit)
      (cfg (.bound i b) none (!b) (p*rad i+digit i) rad digit) := by
  have hc:=LocalUnaryAddress.unary_horner p (rad i) (digit i) [] v
  have hb:Related (layout i b) (.run i b) (fun _=>.bound i b) 
      (LocalUnaryAddress.cfg .outer v (tokens p) (tokens (rad i)) (tokens (digit i)) [] [])
      (cfg (.run i b .outer) v b p rad digit):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases b <;> cases k <;> simp [project,layout,slot,cfg,owners,LocalUnaryAddress.cfg,LocalUnaryAddress.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout i b) (.run i b) (fun _=>.bound i b)
      LocalUnaryAddress.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (.bound i b) none (!b) (p*rad i+digit i) rad digit:=by
    rcases z with ⟨q,r,s⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.bound i b) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hslots:∀ c, s (slot i b c)=LocalUnaryAddress.owners [] (tokens (rad i)) (tokens (digit i)) [] (tokens (p*rad i+digit i)) c:=by
      intro c
      have hh:=congrFun hproj c
      simp [project,layout,List.append_nil] at hh
      exact hh
    cases k with
    | acc c=>
      cases b <;> cases c
      · simpa [owners,slot,LocalUnaryAddress.owners] using hslots .prefix
      · exact hslots .output
      · exact hslots .output
      · simpa [owners,slot,LocalUnaryAddress.owners] using hslots .prefix
    | scratch=>simpa [owners,slot,LocalUnaryAddress.owners] using hslots .scratch
    | radix j=>
      by_cases hj:j=i
      · subst j;simpa [owners,slot,LocalUnaryAddress.owners] using hslots .radix
      · apply hf (.radix j)
        · intro c;cases c <;> simp [layout,slot,hj]
    | digit j=>
      by_cases hj:j=i
      · subst j;simpa [owners,slot,LocalUnaryAddress.owners] using hslots .digit
      · apply hf (.digit j)
        · intro c;cases c <;> simp [layout,slot,hj]
  simpa only [he] using hz

def resultFrom {K:ℕ} (i:Fin K) (p:ℕ) (rad digit:Fin K→ℕ):ℕ :=
  let next:=p*rad i+digit i
  if h:i.val+1<K then resultFrom ⟨i.val+1,h⟩ next rad digit else next
termination_by K-i.val
decreasing_by omega

def ownerFrom {K:ℕ} (i:Fin K) (b:Bool):Bool :=
  if h:i.val+1<K then ownerFrom ⟨i.val+1,h⟩ (!b) else !b
termination_by K-i.val
decreasing_by omega

def priceFrom {K:ℕ} (i:Fin K) (p:ℕ) (rad digit:Fin K→ℕ):ℕ :=
  p*(2*rad i+3)+2*digit i+5+
  (if h:i.val+1<K then priceFrom ⟨i.val+1,h⟩ (p*rad i+digit i) rad digit else 0)
termination_by K-i.val
decreasing_by omega

theorem from_run {K:ℕ} (i:Fin K) (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ) (v:Reg):
    Ticks (TM2.step machine) (priceFrom i p rad digit)
      (cfg (.run i b .outer) v b p rad digit)
      (cfg (.done (ownerFrom i b)) none (ownerFrom i b) (resultFrom i p rad digit) rad digit) := by
  have h₁:=one_stage i b p rad digit v
  rw [priceFrom,resultFrom,ownerFrom]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi,dite_eq_left hi,dite_eq_left hi]
    have h₂:TM2.step machine (cfg (.bound i b) none (!b) (p*rad i+digit i) rad digit)=
        some (cfg (.run ⟨i.val+1,hi⟩ (!b) .outer) none (!b) (p*rad i+digit i) rad digit):=by
      simp [machine,TM2.step,TM2.stepAux,hi,cfg]
    have h₃:=from_run ⟨i.val+1,hi⟩ (!b) (p*rad i+digit i) rad digit none
    have ht:=ticks_join (ticks_join h₁ (ticks_one h₂)) h₃
    convert ht using 1
  · rw [dite_eq_right hi,dite_eq_right hi,dite_eq_right hi]
    have h₂:TM2.step machine (cfg (.bound i b) none (!b) (p*rad i+digit i) rad digit)=
        some (cfg (.done (!b)) none (!b) (p*rad i+digit i) rad digit):=by
      simp [machine,TM2.step,TM2.stepAux,hi,cfg]
    have ht:=ticks_join h₁ (ticks_one h₂)
    convert ht using 1
termination_by K-i.val
decreasing_by omega

theorem resultFrom_address {K:ℕ} (i:Fin K) (p:ℕ) (rad digit:Fin K→ℕ):
    resultFrom i p rad digit =
      p*((List.ofFn rad).drop i.val).prod +
        LocalDense.address ((List.ofFn rad).drop i.val) ((List.ofFn digit).drop i.val) := by
  have hr:i.val<(List.ofFn rad).length:=by simp
  have hd:i.val<(List.ofFn digit).length:=by simp
  rw [resultFrom,List.drop_eq_getElem_cons hr,List.drop_eq_getElem_cons hd]
  simp only [List.getElem_ofFn,List.prod_cons,LocalDense.address]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi,resultFrom_address ⟨i.val+1,hi⟩]
    simp only
    ring
  · rw [dite_eq_right hi]
    have hrad:(List.ofFn rad).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr
      simp;omega
    have hdig:(List.ofFn digit).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr
      simp;omega
    simp [hrad,hdig,LocalDense.address]
termination_by K-i.val
decreasing_by omega

theorem from_zero_address {K:ℕ} (hK:0<K) (rad digit:Fin K→ℕ):
    resultFrom ⟨0,hK⟩ 0 rad digit =
      LocalDense.address (List.ofFn rad) (List.ofFn digit) := by
  rw [resultFrom_address];simp

end SharpSparseBases.Algorithm.Binary.LocalAddressChain
