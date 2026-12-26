module
public import SharpSparseBases.AlgorithmMachineGridScaledAcc
public import SharpSparseBases.AlgorithmMachineDenominatorSelect
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSelectAcc
open Turing StackLinker CountedStackCompiler ConditionalTM2
abbrev Bank:=GridScaledAcc.Bank⊕DenominatorSelect.Bank
inductive Phase | select (q:DenominatorSelect.Phase) | add (q:GridScaledAcc.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg

def selectSlot : DenominatorSelect.Bank→Bank
  | .out=>.inl (.inl MultiplierProduct.stream)
  | k=>.inr k
def selectLayout:Layout DenominatorSelect.Alphabet Alphabet:=
  ⟨⟨selectSlot,by intro k l h;cases k <;> cases l <;> simp_all [selectSlot]⟩,fun _=>Equiv.refl Bool⟩
def addLayout:Layout GridScaledAcc.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .select q=>relocate selectLayout .select (fun _=>.add (.rev .move)) (DenominatorSelect.machine q)
  | .add q=>relocate addLayout .add (fun _=>.done) (GridScaledAcc.machine q)
  | .done=>.halt
def owners (s:GridScaledAcc.Bank→List Bool) (source ix:List Bool):Bank→List Bool
  | .inl k=>s k
  | .inr k=>DenominatorSelect.owners source ix [] [] [] k
def cfg (q:Option Phase) (v:Reg) (s:GridScaledAcc.Bank→List Bool) (source ix:List Bool):Cfg:=
  ⟨q,v,owners s source ix⟩
def accOwners (w x a:ℕ) (factors:List Bool):GridScaledAcc.Bank→List Bool:=
  GridScaledAcc.owners (MultiplierProduct.owners [] [] [] factors []) (bits w x) (bits w a) []
def start (w x a i:ℕ) (ds:List ℕ):Cfg :=
  cfg (some (.select (.head false))) none (accOwners w x a []) (MultiplierProduct.wire w ds) (List.replicate i false)

theorem select_run (w x a:ℕ) (pre post:List ℕ) (skip:ℕ):
    ∃ t≤3*(MultiplierProduct.wire w (pre++skip::post)).length+pre.length+5,
      Ticks (TM2.step machine) t
        (start w x a pre.length (pre++skip::post))
        (cfg (some (.add (.rev .move))) none (accOwners w x a (MultiplierProduct.wire w (pre++post)))
          (MultiplierProduct.wire w (pre++skip::post)) []) := by
  let ds:=MultiplierProduct.wire w (pre++skip::post)
  let ys:=MultiplierProduct.wire w (pre++post)
  obtain ⟨t,ht,hc⟩:=DenominatorSelect.actual_denominators w pre post skip
  have hb:Related selectLayout .select (fun _=>.add (.rev .move))
      (DenominatorSelect.cfg (some (.head false)) none ds (List.replicate pre.length false) [] [] [])
      (start w x a pre.length (pre++skip::post)):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,selectLayout,selectSlot,start,cfg,owners,accOwners,DenominatorSelect.cfg,DenominatorSelect.owners,MultiplierProduct.owners,MultiplierProduct.stream,GridScaledAcc.owners,ds]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run selectLayout .select (fun _=>.add (.rev .move))
    DenominatorSelect.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.add (.rev .move))) none (accOwners w x a ys) ds []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.add (.rev .move)) at hq
    change r=none at hr
    subst q;subst r
    congr 1;funext k
    have hs (c:DenominatorSelect.Bank):st (selectSlot c)=DenominatorSelect.owners ds [] [] [] ys c:=by
      have hh:=congrFun hproj c
      simp [project,selectLayout,DenominatorSelect.cfg] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | source=>exact hs .source
      | index=>exact hs .index
      | saved=>exact hs .saved
      | rev=>exact hs .rev
      | out=>exact hf _ (by intro c;cases c <;> simp [selectLayout,selectSlot])
    | inl k=>
      by_cases hk:k=.inl MultiplierProduct.stream
      · subst k;exact hs .out
      · have hh:=hf (.inl k) (by intro c;cases c <;> simp [selectLayout,selectSlot,hk])
        cases k with
        | inl k=>
          cases k with
          | inl k=>cases k <;> exact hh
          | inr b=>cases b <;> first | exact hh | exact False.elim (hk rfl)
        | inr k=>cases k <;> exact hh
  exact ⟨t,ht,he ▸ hz⟩

theorem encoded_select_add (w x a:ℕ) (pre post:List ℕ) (skip:ℕ)
    (hx:x<2^w) (hy:∀y∈pre++post,0<y ∧ y<2^w) (h:x*(pre++post).prod+a<2^w):
    ∃ t≤3*(MultiplierProduct.wire w (pre++skip::post)).length+pre.length+5+
      (pre++post).length*(20*w^2+21*w+9)+11*w+14,∃ v,
      Ticks (TM2.step machine) t
        (start w x a pre.length (pre++skip::post))
        (cfg none v (GridScaledAcc.owners (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x*(pre++post).prod+a)))
          (MultiplierProduct.wire w (pre++skip::post)) []) := by
  let ds:=MultiplierProduct.wire w (pre++skip::post)
  let ys:=MultiplierProduct.wire w (pre++post)
  let so:=GridScaledAcc.owners (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (x*(pre++post).prod+a))
  obtain ⟨t,ht,h₁⟩:=select_run w x a pre post skip
  obtain ⟨u,hu,v,hc⟩:=GridScaledAcc.encoded_scaled_add w x a (pre++post) hx hy h
  have hb:Related addLayout .add (fun _=>.done)
      (GridScaledAcc.cfg (some (.rev .move)) none (MultiplierProduct.owners [] [] [] ys []) (bits w x) (bits w a) [])
      (cfg (some (.add (.rev .move))) none (accOwners w x a ys) ds []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((accOwners w x a ys k).map id)=_
    simp [accOwners,GridScaledAcc.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run addLayout .add (fun _=>.done)
    GridScaledAcc.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) v so ds []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=v at hr
    subst q;subst r
    congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k; change (st (.inl k)).map id=so k at hh; change st (.inl k)=so k; simpa using hh
    | inr k=>exact hf _ (fun _=>by simp [addLayout])
  have hlast:TM2.step machine (cfg (some .done) v so ds [])=some (cfg none v so ds []):=rfl
  exact ⟨_,by omega,v,ticks_join (ticks_join h₁ (he ▸ hz)) (ticks_one hlast)⟩

end SharpSparseBases.Algorithm.Binary.GridSelectAcc
