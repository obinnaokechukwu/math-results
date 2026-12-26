module
public import SharpSparseBases.AlgorithmMachineMultiplierProductLoop
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineAddPair
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridScaledAcc
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Extra | num | old | work | packet | scratch | new deriving DecidableEq, Fintype, Repr
abbrev Bank:=MultiplierProduct.Bank⊕Extra
inductive Phase | rev (q:ReverseMove.Phase) | mult (q:MultiplierProduct.Phase) | add (q:AddPair.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg

def revSlot : ReverseMove.Bank→Bank
  | .word=>.inr .num
  | .out=>.inl (.inl .multiplier)
def revLayout:Layout ReverseMove.Alphabet Alphabet where
  slot:=⟨revSlot,by intro x y h;cases x <;> cases y <;> simp_all [revSlot]⟩
  symbols:=fun _=>Equiv.refl Bool
def multLayout:Layout MultiplierProduct.Alphabet Alphabet where
  slot:=⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  symbols:=fun _=>Equiv.refl Bool
def addSlot:AddPair.Bank→Bank
  | .x=>.inl MultiplierProduct.result | .y=>.inr .old | .work=>.inr .work
  | .packet=>.inr .packet | .scratch=>.inr .scratch | .out=>.inr .new
def addLayout:Layout AddPair.Alphabet Alphabet where
  slot:=⟨addSlot,by intro k l h;cases k <;> cases l <;> simp_all [addSlot,MultiplierProduct.result]⟩
  symbols:=fun _=>Equiv.refl Bool

def machine:Phase→Stmt
  | .rev q=>relocate revLayout .rev (fun _=>.mult .next) (ReverseMove.machine q)
  | .mult q=>relocate multLayout .mult (fun _=>.add (.pack .first)) (MultiplierProduct.machine q)
  | .add q=>relocate addLayout .add (fun _=>.done) (AddPair.machine q)
  | .done=>.halt

def owners (mult:MultiplierProduct.Bank→List Bool) (num old new:List Bool):Bank→List Bool
  | .inl k=>mult k | .inr .num=>num | .inr .old=>old | .inr .new=>new | .inr _=>[]
def cfg (p:Option Phase) (r:Reg) (mult:MultiplierProduct.Bank→List Bool) (num old new:List Bool):Cfg:=
  ⟨p,r,owners mult num old new⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | rev q=>simp only [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | mult q=>simp only [machine,relocate_calls];exact (MultiplierProduct.stack_calls q).trans (by decide)
  | add q=>simp only [machine,relocate_calls];exact AddPair.stack_calls q
  | done=>simp [machine,stackCalls]

theorem rev_run (w x a:ℕ) (ys:List ℕ):
    Ticks (TM2.step machine) (w+2)
      (cfg (some (.rev .move)) none (MultiplierProduct.owners [] [] [] (MultiplierProduct.wire w ys) [])
        (bits w x) (bits w a) [])
      (cfg (some (.mult .next)) none (MultiplierProduct.input w x ys).stk [] (bits w a) []) := by
  have hc:=ReverseMove.encoded (bits w x) [] none
  simp only [bits_length,List.append_nil] at hc
  have hb:Related revLayout .rev (fun _=>.mult .next)
      (ReverseMove.cfg (some .move) none (bits w x) [])
      (cfg (some (.rev .move)) none (MultiplierProduct.owners [] [] [] (MultiplierProduct.wire w ys) [])
        (bits w x) (bits w a) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,revLayout,revSlot,cfg,owners,MultiplierProduct.owners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run revLayout .rev (fun _=>.mult .next) ReverseMove.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.mult .next)) none (MultiplierProduct.input w x ys).stk [] (bits w a) []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.mult .next) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:ReverseMove.Bank):st (revSlot c)=
        (ReverseMove.cfg none none [] (bits w x).reverse).stk c:=by
      have hh:=congrFun hproj c
      simp [project,revLayout] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | num=>exact hs .word
      | old|new|work|packet|scratch=>exact hf _ (by intro c;cases c <;> simp [revLayout,revSlot])
    | inl k=>
      by_cases hk:k=.inl .multiplier
      · subst k;exact hs .out
      · have hh:=hf (.inl k) (by intro c;cases c <;> simp [revLayout,revSlot,hk])
        cases k with
        | inl k=>cases k <;> first | exact False.elim (hk rfl) | exact hh
        | inr b=>cases b <;> exact hh
  exact he ▸ hz

theorem mult_run (w x a:ℕ) (ys:List ℕ) (hx:x<2^w) (hy:∀y∈ys,0<y ∧ y<2^w) (h:x*ys.prod<2^w):
    ∃ t≤ys.length*(20*w^2+21*w+9)+w+3,Ticks (TM2.step machine) t
      (cfg (some (.mult .next)) none (MultiplierProduct.input w x ys).stk [] (bits w a) [])
      (cfg (some (.add (.pack .first))) none (MultiplierProduct.output w (x*ys.prod)).stk [] (bits w a) []) := by
  obtain ⟨t,ht,hc⟩:=MultiplierProduct.encoded w x ys hx hy h
  have hb:Related multLayout .mult (fun _=>.add (.pack .first))
      (MultiplierProduct.input w x ys)
      (cfg (some (.mult .next)) none (MultiplierProduct.input w x ys).stk [] (bits w a) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((MultiplierProduct.input w x ys).stk k).map id=_
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run multLayout .mult (fun _=>.add (.pack .first))
      MultiplierProduct.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.add (.pack .first))) none (MultiplierProduct.output w (x*ys.prod)).stk [] (bits w a) []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.add (.pack .first)) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,multLayout] at hh
      exact hh
    | inr k=>cases k <;> exact hf _ (fun _=>by simp [multLayout])
  exact ⟨t,ht,he ▸ hz⟩

theorem add_run (w x a:ℕ) (h:x+a<2^w):
    ∃ t≤9*w+7,∃ v,Ticks (TM2.step machine) t
      (cfg (some (.add (.pack .first))) none (MultiplierProduct.output w x).stk [] (bits w a) [])
      (cfg (some .done) v (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x+a))) := by
  obtain ⟨t,ht,v,hc⟩:=AddPair.encoded w x a h none
  have hb:Related addLayout .add (fun _=>.done) (AddPair.input w x a none)
      (cfg (some (.add (.pack .first))) none (MultiplierProduct.output w x).stk [] (bits w a) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,addLayout,addSlot,cfg,owners,MultiplierProduct.output,MultiplierProduct.cfg,MultiplierProduct.owners,AddPair.input,AddPair.owners,MultiplierProduct.result]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run addLayout .add (fun _=>.done) AddPair.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) v (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x+a)):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=v at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:AddPair.Bank):st (addSlot c)=(AddPair.output w (x+a) v).stk c:=by
      have hh:=congrFun hproj c
      simp [project,addLayout] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | num=>exact hf _ (by intro c;cases c <;> simp [addLayout,addSlot])
      | old=>exact hs .y
      | work=>exact hs .work
      | packet=>exact hs .packet
      | scratch=>exact hs .scratch
      | new=>exact hs .out
    | inl k=>
      by_cases hk:k=MultiplierProduct.result
      · subst k;exact hs .x
      · have hh:=hf (.inl k) (by intro c;cases c <;> simp [addLayout,addSlot,hk])
        cases k with
        | inl k=>cases k <;> exact hh
        | inr b=>cases b <;> first | exact hh | exact False.elim (hk rfl)
  exact ⟨t,ht,v,he ▸ hz⟩

theorem encoded_scaled_add (w x a:ℕ) (ys:List ℕ) (hx:x<2^w)
    (hy:∀y∈ys,0<y ∧ y<2^w) (h:x*ys.prod+a<2^w):
    ∃ t≤ys.length*(20*w^2+21*w+9)+11*w+13,∃ v,
      Ticks (TM2.step machine) t
      (cfg (some (.rev .move)) none (MultiplierProduct.owners [] [] [] (MultiplierProduct.wire w ys) [])
        (bits w x) (bits w a) [])
      (cfg none v (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x*ys.prod+a))) := by
  have h₁:=rev_run w x a ys
  obtain ⟨t,ht,h₂⟩:=mult_run w x a ys hx hy (by omega)
  obtain ⟨u,hu,v,h₃⟩:=add_run w (x*ys.prod) a h
  have hh:TM2.step machine (cfg (some .done) v (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x*ys.prod+a)))=
      some (cfg none v (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x*ys.prod+a))):=rfl
  exact ⟨_,by omega,v,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.GridScaledAcc
