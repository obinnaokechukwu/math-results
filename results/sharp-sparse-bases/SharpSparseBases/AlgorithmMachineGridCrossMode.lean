module
public import SharpSparseBases.AlgorithmMachineGridAtomScaleSource
public import SharpSparseBases.AlgorithmMachineGridZeroWord
public import SharpSparseBases.AlgorithmMachineUnaryEqual
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCrossMode
open Turing ConditionalTM2 StackLinker
abbrev Bank:=UnaryEqual.Bank⊕GridZeroWord.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | eq (p:UnaryEqual.Phase) | zero (eq:Bool) (p:GridZeroWord.Phase) | done (vanish:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def eqLayout:Layout UnaryEqual.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def zeroLayout:Layout GridZeroWord.Alphabet Alphabet:=⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .eq p=>relocate eqLayout .eq (fun v=>.zero (v.getD false) (.scan true)) (UnaryEqual.machine p)
  | .zero eq p=>relocate zeroLayout (.zero eq) (fun v=>.done (eq || v.getD false)) (GridZeroWord.machine p)
  | .done v=>.load (fun _=>some v) .halt
def owners (x y w B:ℕ):Bank→List Bool
  | .inl k=>UnaryEqual.owners (RowLookup.tokens x) (RowLookup.tokens y) [] [] k
  | .inr k=>GridZeroWord.owners (bits w B) [] k
def cfg (p:Option Phase) (r:Reg) (x y w B:ℕ):Cfg:=⟨p,r,owners x y w B⟩
theorem eq_run (x y w B:ℕ) (r:Reg):
    ∃ t≤2*(x+y)+5,Ticks (TM2.step machine) t
      (cfg (some (.eq .left)) r x y w B)
      (cfg (some (.zero (decide (x=y)) (.scan true))) (some (decide (x=y))) x y w B):=by
  obtain ⟨t,ht,hc⟩:=UnaryEqual.encoded x y r
  have hb:Related eqLayout .eq (fun v=>.zero (v.getD false) (.scan true))
      (UnaryEqual.cfg .left r (RowLookup.tokens x) (RowLookup.tokens y) [] [])
      (cfg (some (.eq .left)) r x y w B):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (UnaryEqual.owners (RowLookup.tokens x) (RowLookup.tokens y) [] [] k).map id = _
    simp [UnaryEqual.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run eqLayout .eq (fun v=>.zero (v.getD false) (.scan true))
    UnaryEqual.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.zero (decide (x=y)) (.scan true))) (some (decide (x=y))) x y w B:=by
    rcases z with ⟨p,v,s⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.zero (decide (x=y)) (.scan true)) at hp
    change v=some (decide (x=y)) at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have h:=congrFun hpr k;change (s (.inl k)).map id=UnaryEqual.owners (RowLookup.tokens x) (RowLookup.tokens y) [] [] k at h;simpa [owners] using h
    | inr k=>exact hf (.inr k) (by intro i;simp [eqLayout])
  exact ⟨t,ht,he ▸ hz⟩
theorem zero_run (eq:Bool) (x y w B:ℕ) (h:B<2^w) (r:Reg):
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.zero eq (.scan true))) r x y w B)
      (cfg (some (.done (eq || decide (B=0)))) (some (decide (B=0))) x y w B):=by
  have hc:=GridZeroWord.encoded w B h r
  have hb:Related zeroLayout (.zero eq) (fun v=>.done (eq || v.getD false))
      (GridZeroWord.cfg (some (.scan true)) r (bits w B) [])
      (cfg (some (.zero eq (.scan true))) r x y w B):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridZeroWord.owners (bits w B) [] k).map id = _
    simp [GridZeroWord.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run zeroLayout (.zero eq) (fun v=>.done (eq || v.getD false))
    GridZeroWord.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.done (eq || decide (B=0)))) (some (decide (B=0))) x y w B:=by
    rcases z with ⟨p,v,s⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.done (eq || decide (B=0))) at hp
    change v=some (decide (B=0)) at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inr k=>have hh:=congrFun hpr k;change (s (.inr k)).map id=GridZeroWord.owners (bits w B) [] k at hh;simpa [owners] using hh
    | inl k=>exact hf (.inl k) (by intro i;simp [zeroLayout])
  exact he ▸ hz
theorem encoded (x y w B:ℕ) (h:B<2^w) (r:Reg):
    ∃ t≤2*(x+y)+2*w+9,Ticks (TM2.step machine) t
      (cfg (some (.eq .left)) r x y w B)
      (cfg none (some (decide (x=y ∨ B=0))) x y w B):=by
  obtain ⟨t,ht,h₁⟩:=eq_run x y w B r
  have h₂:=zero_run (decide (x=y)) x y w B h (some (decide (x=y)))
  have h₃:TM2.step machine (cfg (some (.done (decide (x=y) || decide (B=0)))) (some (decide (B=0))) x y w B)=
      some (cfg none (some (decide (x=y ∨ B=0))) x y w B):=by
    by_cases h:x=y <;> by_cases hz:B=0 <;> simp [h,hz,TM2.step,TM2.stepAux,machine,cfg]
  exact ⟨_,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
theorem encoded_source {d a R N:ℕ} {b:Fin d→ℕ}
    (q:Fin R × Fin R × Fin d × (Fin a→SharpSparseBases.CrossIndex b (Fin N))) (w B:ℕ) (h:B<2^w) (r:Reg):
    ∃ t≤2*(q.1.val+q.2.1.val)+2*w+9,Ticks (TM2.step machine) t
      (cfg (some (.eq .left)) r q.1.val q.2.1.val w B)
      (cfg none (some (decide (q.1=q.2.1 ∨ B=0))) q.1.val q.2.1.val w B):=by
  have he:decide (q.1.val=q.2.1.val ∨ B=0)=decide (q.1=q.2.1 ∨ B=0):=by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  rw [←he]
  exact encoded q.1.val q.2.1.val w B h r
end SharpSparseBases.Algorithm.Binary.GridCrossMode
