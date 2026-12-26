module
public import SharpSparseBases.AlgorithmMachineGridWithinGeometry
public import SharpSparseBases.AlgorithmMachineUnaryEqual
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridWithinGeometryJoin
open Turing ConditionalTM2 StackLinker GridJobs
abbrev Bank (d:ℕ):=GridPairLoop.Bank (d*2)⊕UnaryEqual.Bank
inductive Phase (d:ℕ) | tuple (q:GridPairLoop.Phase d) | last (eqTuple:Bool) (q:UnaryEqual.Phase) | done (flag:Bool)
deriving Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
def tupleLayout (d:ℕ):Layout (GridPairLoop.Alphabet (L:=d*2)) (Alphabet (d:=d)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def lastLayout (d:ℕ):Layout UnaryEqual.Alphabet (Alphabet (d:=d)):=
  ⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {d:ℕ}:Phase d→Stmt d
  | .tuple q=>relocate (tupleLayout d) .tuple (fun r=>.last (r.getD false) .left) (GridPairLoop.machine withinPair q)
  | .last eq q=>relocate (lastLayout d) (.last eq) (fun r=>.done (!eq && r.getD false)) (UnaryEqual.machine q)
  | .done flag=>.load (fun _=>some flag) .halt
def owners {d:ℕ} (ranks:Fin (d*2)→ℕ) (x y:ℕ):Bank d→List Bool
  | .inl k=>GridPairLoop.owners (fun _=>0) ranks k
  | .inr k=>UnaryEqual.owners (RowLookup.tokens x) (RowLookup.tokens y) [] [] k
def cfg {d:ℕ} (q:Option (Phase d)) (r:Reg) (ranks:Fin (d*2)→ℕ) (x y:ℕ):Cfg d:=⟨q,r,owners ranks x y⟩

theorem tuple_run {d:ℕ} {b:Fin d→ℕ} (p q:GridIndex b) (x y U:ℕ) (hU:∀i,b i≤U) (r:Reg):
    ∃ t≤d*(8*U+12)+1,
      Ticks (TM2.step machine) t
        (cfg (some (.tuple (GridPairLoop.start true))) r (withinRanks p q) x y)
        (cfg (some (.last (decide (p=q)) .left)) (some (decide (p=q))) (withinRanks p q) x y):=by
  obtain ⟨t,ht,hc⟩:=encoded_within_tuple_eq p q U hU r
  have hb:Related (tupleLayout d) .tuple (fun r=>.last (r.getD false) .left)
      (GridPairLoop.cfg (some (GridPairLoop.start true)) r (fun _=>0) (withinRanks p q))
      (cfg (some (.tuple (GridPairLoop.start true))) r (withinRanks p q) x y):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (GridPairLoop.owners (fun _=>0) (withinRanks p q) k).map id=_
    simp [GridPairLoop.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (tupleLayout d) .tuple (fun r=>.last (r.getD false) .left)
    (GridPairLoop.machine withinPair) machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.last (decide (p=q)) .left)) (some (decide (p=q))) (withinRanks p q) x y:=by
    rcases z with ⟨l,v,st⟩
    obtain ⟨hl,hv,hproj⟩:=hr
    change l=some (.last (decide (p=q)) .left) at hl
    change v=some (decide (p=q)) at hv
    subst l;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,tupleLayout,GridPairLoop.cfg] at hh;exact hh
    | inr k=>exact hf _ (by intro j;simp [tupleLayout])
  exact ⟨t,ht,he ▸ hz⟩

theorem last_run {d:ℕ} (eq:Bool) (ranks:Fin (d*2)→ℕ) (x y:ℕ) (r:Reg):
    ∃ t≤2*(x+y)+5,
      Ticks (TM2.step machine) t (cfg (some (.last eq .left)) r ranks x y)
        (cfg (some (.done (!eq && decide (x=y)))) (some (decide (x=y))) ranks x y):=by
  obtain ⟨t,ht,hc⟩:=UnaryEqual.encoded x y r
  have hb:Related (lastLayout d) (.last eq) (fun r=>.done (!eq && r.getD false))
      (UnaryEqual.cfg .left r (RowLookup.tokens x) (RowLookup.tokens y) [] [])
      (cfg (some (.last eq .left)) r ranks x y):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (UnaryEqual.owners (RowLookup.tokens x) (RowLookup.tokens y) [] [] k).map id=_
    simp [UnaryEqual.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (lastLayout d) (.last eq) (fun r=>.done (!eq && r.getD false))
    UnaryEqual.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.done (!eq && decide (x=y)))) (some (decide (x=y))) ranks x y:=by
    rcases z with ⟨l,v,st⟩
    obtain ⟨hl,hv,hproj⟩:=hr
    change l=some (.done (!eq && decide (x=y))) at hl
    change v=some (decide (x=y)) at hv
    subst l;subst v;congr 1;funext k
    cases k with
    | inr k=>have hh:=congrFun hproj k;simp [project,lastLayout] at hh;exact hh
    | inl k=>exact hf _ (by intro j;simp [lastLayout])
  exact ⟨t,ht,he ▸ hz⟩

theorem encoded {d:ℕ} {b:Fin d→ℕ} (p q:GridIndex b) (x y U:ℕ) (hU:∀i,b i≤U) (r:Reg):
    ∃ t≤d*(8*U+12)+2*(x+y)+7,
      Ticks (TM2.step machine) t (cfg (some (.tuple (GridPairLoop.start true))) r (withinRanks p q) x y)
        (cfg none (some (decide (x=y ∧ p≠q))) (withinRanks p q) x y):=by
  obtain ⟨t,ht,h₁⟩:=tuple_run p q x y U hU r
  obtain ⟨s,hs,h₂⟩:=last_run (decide (p=q)) (withinRanks p q) x y (some (decide (p=q)))
  have he:(!decide (p=q) && decide (x=y))=decide (x=y ∧ p≠q):=by
    by_cases hp:p=q <;> by_cases hx:x=y <;> simp [hp,hx]
  rw [he] at h₂
  have h₃:TM2.step machine (cfg (some (.done (decide (x=y ∧ p≠q)))) (some (decide (x=y))) (withinRanks p q) x y)=
    some (cfg none (some (decide (x=y ∧ p≠q))) (withinRanks p q) x y):=rfl
  exact ⟨t+s+1,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩

theorem encoded_source {d R N a:ℕ} {b:Fin d→ℕ} (q:WithinIndex (Fin R) (Fin N) b) (U:ℕ) (hU:∀i,b i≤U) (r:Reg):
    let x:=q.2.1.2.val
    let y:=q.2.2.2.val
    let ranks:=withinRanks q.2.1.1 q.2.2.1
    ∃ t≤d*(8*U+12)+2*(x+y)+7,
      Ticks (TM2.step machine) t (cfg (some (.tuple (GridPairLoop.start true))) r ranks x y)
        (cfg none (some (geometry (a:=a) (.inr (.inl q)))) ranks x y):=by
  dsimp only
  obtain ⟨t,ht,h⟩:=encoded q.2.1.1 q.2.2.1 q.2.1.2.val q.2.2.2.val U hU r
  refine ⟨t,ht,?_⟩
  have he:decide (q.2.1.2.val=q.2.2.2.val ∧ q.2.1.1≠q.2.2.1)=geometry (a:=a) (.inr (.inl q)):=by
    unfold geometry
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact and_congr_left' Fin.val_inj
  rwa [he] at h


end SharpSparseBases.Algorithm.Binary.GridWithinGeometryJoin
