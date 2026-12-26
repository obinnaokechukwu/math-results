module
public import SharpSparseBases.AlgorithmMachineParameterFloorProduct
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual sample T and T0: numerator capacity is physically counted
once; a paid copy preserves T before the real unary floor division.
The preserved T owner is the source for subsequent grid B and RT. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleT0
open Turing StackLinker CountedStackCompiler ConditionalTM2 LocalOdometer
variable {d:ℕ}
inductive Bank (d:ℕ) | floor (k:ParameterFloorProduct.Bank (d+1) 5) | T | saved | rev
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | num (p:CapacityUnary.Phase (d+1)) | copy (p:CopyWord.Phase)
 | floor (p:ParameterFloorProduct.Phase (d+1) 5) | done
deriving DecidableEq,Repr
instance :Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def numSlot:CapacityUnary.Bank (d+1)→Bank d
 | .axis k=>.floor (.num k) | .count=>.T
def numLayout (d:ℕ):Layout (CapacityUnary.Alphabet (K:=d+1)) (Alphabet d):=
 ⟨⟨numSlot,by intro a b e;cases a <;> cases b <;> simp_all [numSlot]⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CopyWord.Bank→Bank d
 | .source=>.T | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.floor (.div .numerator)
def copyLayout (d:ℕ):Layout CopyWord.Alphabet (Alphabet d):=
 ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def floorLayout (d:ℕ):Layout (ParameterFloorProduct.Alphabet (K:=d+1) (L:=5)) (Alphabet d):=
 ⟨⟨Bank.floor,fun _ _ e=>Bank.floor.inj e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase d→Stmt d
 | .num p=>relocate (numLayout d) Phase.num (fun _=>.copy (.read false)) (CapacityUnary.machine p)
 | .copy p=>relocate (copyLayout d) Phase.copy (fun _=>.floor (.den .push)) (CopyWord.machine p)
 | .floor p=>relocate (floorLayout d) Phase.floor (fun _=>.done) (ParameterFloorProduct.machine p)
 | .done=>.halt
def owners (p:State (d+1)) (q:State 5):Bank d→List Bool
 | .floor k=>ParameterFloorProduct.owners p q 0 0 0 k
 | _=>[]
def input (p:Fin (d+1)→ℕ) (q:Fin 5→ℕ):Cfg d:=
 ⟨some (.num .push),none,owners (initialState p) (initialState q)⟩
def quotaKey (d:ℕ):Bank d:=.floor (.div .out)
theorem stack_calls (q:Phase d):stackCalls (machine q)≤3:=by
 cases q with
 | num q=>rw [machine,relocate_calls];exact CapacityUnary.stack_calls q
 | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
 | floor q=>rw [machine,relocate_calls];exact ParameterFloorProduct.stack_calls q
 | done=>simp [machine,stackCalls]
theorem encoded_products (p:Fin (d+1)→ℕ) (q:Fin 5→ℕ) (U:ℕ)
    (hp:∀i,0<p i) (hq:∀i,0<q i) (hU:∀i,p i≤U) (hV:∀i,q i≤U):
    let T:=(List.ofFn p).prod
    let D:=(List.ofFn q).prod
    ∃n≤T*CapacityUnary.stageClock (d+1) U+1+(3*T+4)+D*CapacityUnary.stageClock 5 U+1+(T+1)*(3*D+5)+4,∃z,
      Ticks (TM2.step machine) n (input p q) ⟨none,none,z⟩ ∧ z .T=List.replicate T true ∧
      z (quotaKey d)=List.replicate (T/D) true:=by
  intro T D
  obtain ⟨n,hn,hN⟩:=CapacityUnary.encoded_capacity p hp U hU
  rw [CapacityUnary.capacity_product p hp] at hn hN
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (numLayout d) Phase.num (fun _=>.copy (.read false))
    CapacityUnary.machine machine (fun _=>rfl) hN (b:=input p q) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hT:s .T=List.replicate T true:=by
    have H:=congrFun hSP .count;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  obtain ⟨b,hB,hBP,hBF⟩:=halt_to_next (copyLayout d) Phase.copy (fun _=>.floor (.den .push))
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy (List.replicate T true) (some true))
    (b:=⟨some (.copy (.read false)),some true,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k with
      | source=>exact hT
      | _=>exact hSF _ (by intro k e;cases k <;> cases e)⟩
  have hBT:b .T=List.replicate T true:=by
    have H:=congrFun hBP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  let ps:=iterate (initialState p) T
  have hProj:project (floorLayout d) b=(ParameterFloorProduct.cfg (some (.den .push)) none ps (initialState q) T 0 0).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | num k=>
      have H:=congrFun hSP (.axis k);change List.map id _=_ at H;rw [List.map_id] at H
      exact (hBF _ (by intro j e;cases j <;> cases e)).trans H
    | den k=>exact (hBF _ (by intro j e;cases j <;> cases e)).trans (hSF _ (by intro j e;cases j <;> cases e))
    | div k=>cases k with
      | numerator=>
        have H:=congrFun hBP .forwardCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      | _=>exact (hBF _ (by intro j e;cases j <;> cases e)).trans (hSF _ (by intro j e;cases j <;> cases e))
  obtain ⟨m,hm,hDen⟩:=ParameterFloorProduct.denominatorRun q hq U hV ps T
  let qs:=iterate (initialState q) D
  have hD:0<D:=by unfold D;exact List.prod_pos (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hq i)
  obtain ⟨k,hk,hDiv⟩:=ParameterFloorProduct.divideRun ps qs T D hD
  have hNext:Ticks (TM2.step ParameterFloorProduct.machine) 1
    (ParameterFloorProduct.cfg (some .nextDiv) (some true) ps qs T D 0)
    (ParameterFloorProduct.cfg (some (.div .start)) none ps qs T D 0):=ticks_one rfl
  have hStop:Ticks (TM2.step ParameterFloorProduct.machine) 1
    (ParameterFloorProduct.cfg (some .done) none ps qs 0 D (T/D))
    (ParameterFloorProduct.cfg none none ps qs 0 D (T/D)):=ticks_one rfl
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (floorLayout d) Phase.floor (fun _=>.done)
    ParameterFloorProduct.machine machine (fun _=>rfl) (ticks_join (ticks_join (ticks_join hDen hNext) hDiv) hStop)
    (b:=⟨some (.floor (.den .push)),none,b⟩) ⟨rfl,rfl,hProj⟩
  have hEnd:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join hS hB) hZ) hEnd,?_,?_⟩
  · simp only [List.length_replicate] at *
    change n≤T*CapacityUnary.stageClock (d+1) U+1 at hn
    change m≤D*CapacityUnary.stageClock 5 U+1 at hm
    omega
  · exact (hZF _ (by intro k e;cases e)).trans hBT
  · have H:=congrFun hZP (.div .out);change List.map id _=_ at H;rw [List.map_id] at H;exact H
theorem encoded_source (r A v:ℕ) (b:Fin d→ℕ) (U:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U):
    let T:=r*∏i,b i
    let D:=2^v*(32*A*(v+1)^2)
    ∃n≤T*CapacityUnary.stageClock (d+1) U+1+(3*T+4)+D*CapacityUnary.stageClock 5 U+1+(T+1)*(3*D+5)+4,∃z,
      Ticks (TM2.step machine) n (input (ParameterFloorProduct.sourceNumerator r b) (ParameterFloorProduct.sourceDenominator A v)) ⟨none,none,z⟩ ∧
      z .T=List.replicate T true ∧ z (quotaKey d)=List.replicate (T/D) true:=by
  intro T D
  have hp:∀i,0<ParameterFloorProduct.sourceNumerator r b i:=by intro i;refine Fin.cases ?_ (fun j=>?_) i;exact hr;exact hb j
  have hq:∀i,0<ParameterFloorProduct.sourceDenominator A v i:=by
    intro i;fin_cases i <;> simp [ParameterFloorProduct.sourceDenominator,hA]
  have H:=encoded_products _ _ U hp hq hU hV
  rw [ParameterFloorProduct.numerator_exact,ParameterFloorProduct.denominator_exact] at H
  exact H
end SharpSparseBases.Algorithm.Binary.SampleT0
