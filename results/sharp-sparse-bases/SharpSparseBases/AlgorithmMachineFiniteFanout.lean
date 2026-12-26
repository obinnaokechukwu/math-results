module
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic

/-! Physically populate every nonpersistent bank of a fixed child
layout from designated retained parameter owners. The same retained
source may be used by any number of physical copies, each charged.
Persistent child banks are framed; the scratch inventory is the
actual fixed finite bank set, not a dynamic table of words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FiniteFanout
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
inductive Bank (B:Type) (S:ℕ) | child (b:B) | source (i:Fin S) | work deriving DecidableEq,Fintype,Repr
abbrev Alphabet {B:Type} {S:ℕ} (_:Bank B S):=Bool
abbrev Register:=Option Bool
inductive Phase (D:ℕ) | run (p:LocalRouteCopy.Phase D) | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Cfg (B:Type) (S D:ℕ):=TM2.Cfg (@Alphabet B S) (Phase D) Register
abbrev Stmt (B:Type) (S D:ℕ):=TM2.Stmt (@Alphabet B S) (Phase D) Register
def slot {B:Type} {S D:ℕ} (slots:Fin D→B):LocalRouteCopy.Bank S D→Bank B S
  | .source i=>.source i | .dest j=>.child (slots j) | .work=>.work
def layout {B:Type} {S D:ℕ} (slots:Fin D→B) (hs:Function.Injective slots):
    Layout (LocalRouteCopy.Alphabet (S:=S) (D:=D)) (@Alphabet B S) where
  slot:=⟨slot slots,by
    intro a b h
    cases a <;> cases b <;> simp_all [slot]
    exact hs h⟩
  symbols:=fun _=>Equiv.refl Bool
def machine {B:Type} {S D:ℕ} (slots:Fin D→B) (hs:Function.Injective slots) (route:Fin D→Fin S):Phase D→Stmt B S D
  | .run p=>relocate (layout slots hs) Phase.run (fun _=>.done) (LocalRouteCopy.machine route p)
  | .done=>.halt
def owners {B:Type} {S:ℕ} (child:B→List Bool) (src:Fin S→List Bool):Bank B S→List Bool
  | .child b=>child b | .source i=>src i | .work=>[]
def cfg {B:Type} {S D:ℕ} (p:Option (Phase D)) (r:Register) (child:B→List Bool) (src:Fin S→List Bool):Cfg B S D:=
  ⟨p,r,owners child src⟩
theorem calls {B:Type} {S D:ℕ} (slots:Fin D→B) (hs:Function.Injective slots) (route:Fin D→Fin S) (p:Phase D):
    stackCalls (machine slots hs route p)≤3:=by
  cases p with
  | run p=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls route p
  | done=>simp [machine,stackCalls]
theorem encoded_active {B:Type} [DecidableEq B] {S D:ℕ} (slots:Fin D→B) (hs:Function.Injective slots) (route:Fin D→Fin S)
    (child:B→List Bool) (src:Fin S→List Bool) (hD:0<D) (hempty:∀ j,child (slots j)=[]):
    ∃ z, Ticks (TM2.step (machine slots hs route)) (LocalRouteCopy.priceFrom route ⟨0,hD⟩ src)
      (cfg (some (.run (LocalRouteCopy.firstPhase D))) none child src) z ∧ z.l=some .done ∧ z.var=none ∧
      (∀ j,z.stk (.child (slots j))=src (route j)) ∧
      (∀ k,(∀ j,k≠slots j)→z.stk (.child k)=child k) ∧
      (∀ i,z.stk (.source i)=src i) ∧ z.stk .work=[] :=by
  have h:=LocalRouteCopy.encoded_from route ⟨0,hD⟩ src (fun _=>[]) none
  have he:(fun j:Fin D=>if (0:ℕ) ≤ j.val then src (route j)++[] else [])=fun j=>src (route j):=by simp
  rw [he] at h
  let e:=layout (S:=S) slots hs
  have hr:Related e Phase.run (fun _=>.done)
      (LocalRouteCopy.cfg (some (.copy ⟨0,hD⟩ .take)) none src (fun _=>[]))
      (cfg (some (.run (LocalRouteCopy.firstPhase D))) none child src):=by
    refine ⟨?_,rfl,?_⟩
    · simp [LocalRouteCopy.firstPhase,hD,LocalRouteCopy.cfg,cfg,Label]
    · funext k
      cases k with
      | dest j=>change (child (slots j)).map id=[];simp [hempty]
      | source i=>change (src i).map id=src i;simp
      | work=>rfl
  obtain ⟨s,hs',hp,hf⟩:=halt_to_next e Phase.run (fun _=>.done) (LocalRouteCopy.machine route)
    (machine slots hs route) (fun _=>rfl) h hr
  refine ⟨_,hs',rfl,rfl,?_,?_,?_,?_⟩
  · intro j;have h:=congrFun hp (.dest j);change (s (.child (slots j))).map id=_ at h;simpa [LocalRouteCopy.owners] using h
  · intro k hk;exact hf _ (by intro j;cases j with
      | dest j=>exact fun h=>hk j (Bank.child.inj h)
      | _=>simp [e,layout,slot])
  · intro i;have h:=congrFun hp (.source i);change (s (.source i)).map id=_ at h;simpa [LocalRouteCopy.owners] using h
  · have h:=congrFun hp LocalRouteCopy.Bank.work;change (s .work).map id=_ at h;simpa [LocalRouteCopy.owners] using h
end SharpSparseBases.Algorithm.Binary.FiniteFanout
