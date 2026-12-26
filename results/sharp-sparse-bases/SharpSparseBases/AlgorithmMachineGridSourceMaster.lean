module
public import SharpSparseBases.AlgorithmMachineGridSharedMasterRun
public import SharpSparseBases.AlgorithmMachineGridSharedFrame
public import SharpSparseBases.AlgorithmMachineGridRawActiveSource
public import SharpSparseBases.AlgorithmMachineGridWithinActiveSource
public import SharpSparseBases.AlgorithmMachineGridCrossActiveSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing ConditionalTM2 StackLinker GridDynamicOwners GridJobs GridLocalPlan GridOnline GridSharedScore
open GridJobIteration
abbrev RawBank d:=GridJobIteration.Bank d 1 (1+1*(d+1))
abbrev WithinBank d:=GridDynamicGeomLoop.Bank d 2 (1+2*(d+1)) (GridWithinGeometryJoin.Bank d)
abbrev CrossBank d a:=GridDynamicCrossLoop.Bank d a
def Banks (d a:ℕ):Fin (d+2)→Type:=
  Fin.cases (RawBank d) (Fin.cases (WithinBank d) (fun _=>CrossBank d a))
instance bankDecEq (d a:ℕ) (i:Fin (d+2)):DecidableEq (Banks d a i):=
  Fin.cases (motive:=fun i=>DecidableEq (Banks d a i)) (inferInstanceAs (DecidableEq (RawBank d)))
    (Fin.cases (motive:=fun j=>DecidableEq (Banks d a j.succ)) (inferInstanceAs (DecidableEq (WithinBank d)))
      (fun _=>inferInstanceAs (DecidableEq (CrossBank d a)))) i
abbrev Bank (d a:ℕ):=GridSharedMaster.Bank (Banks d a) (Shared d)
def raw0 (d:ℕ):RawIndex (Fin 1) (Fin 1) (fun _:Fin d=>1):=(0,(fun _=>0),0)
def within0 (d:ℕ):WithinIndex (Fin 1) (Fin 1) (fun _:Fin d=>1):=(0,((fun _=>0),0),((fun _=>0),0))
def cross0 {d a:ℕ} (axis:Fin d):CrossJobIndex (Fin 1) (Fin 1) (fun _:Fin d=>1) a:=(0,0,axis,(fun _=>(0,((fun _=>0),0))))
abbrev RP (d a:ℕ):=GridJobIteration.Phase d 1 (Fintype.card (OccPair (a:=a) (.inl (raw0 d)))) (1+1*(d+1))
abbrev WP (d a:ℕ):=GridDynamicGeomLoop.Phase d 2 (Fintype.card (OccPair (a:=a) (.inr (.inl (within0 d))))) (1+2*(d+1)) (GridWithinGeometryJoin.Phase d)
abbrev CP (d a:ℕ) (i:Fin d):=GridDynamicCrossLoop.Phase d a (Fintype.card (OccPair (.inr (.inr (cross0 (a:=a) i)))))
def Phases (d a:ℕ):Fin (d+2)→Type:=Fin.cases (RP d a) (Fin.cases (WP d a) (CP d a))
abbrev Phase (d a:ℕ):=GridSharedMaster.Phase (Phases d a)
noncomputable def withinSelect {d:ℕ} (b:Bool):WithinBank d→Option (Shared d)
  | .inl k=>GridSharedScore.select b k
  | .inr _=>none
noncomputable def crossSelect {d a:ℕ} (b:Bool):CrossBank d a→Option (Shared d)
  | .inl (.inl k)=>GridSharedScore.select b k
  | _=>none
noncomputable def selectors {d a:ℕ} (i:Fin (d+2)):Bool→Banks d a i→Option (Shared d):=
  Fin.cases (motive:=fun i=>Bool→Banks d a i→Option (Shared d)) GridSharedScore.select
    (Fin.cases (motive:=fun j=>Bool→Banks d a j.succ→Option (Shared d)) withinSelect (fun _=>crossSelect)) i
theorem selectors_inj {d a:ℕ} (i:Fin (d+2)) (p:Bool) (k l:Banks d a i) (j:Shared d)
    (hk:selectors i p k=some j) (hl:selectors i p l=some j):k=l:=by
  induction i using Fin.cases with
  | zero=>exact ((select_spec p k j).mp hk).symm.trans ((select_spec p l j).mp hl)
  | succ i=>
    induction i using Fin.cases with
    | zero=>
      change withinSelect p k=some j at hk;change withinSelect p l=some j at hl
      cases k with
      | inr k=>simp [withinSelect] at hk
      | inl k=>cases l with
        | inr l=>simp [withinSelect] at hl
        | inl l=>exact congrArg Sum.inl (((select_spec p k j).mp hk).symm.trans ((select_spec p l j).mp hl))
    | succ i=>
      change crossSelect p k=some j at hk;change crossSelect p l=some j at hl
      cases k with
      | inr k=>simp [crossSelect] at hk
      | inl k=>cases k with
        | inr k=>simp [crossSelect] at hk
        | inl k=>cases l with
          | inr l=>simp [crossSelect] at hl
          | inl l=>cases l with
            | inr l=>simp [crossSelect] at hl
            | inl l=>exact congrArg (fun v=>Sum.inl (Sum.inl v)) (((select_spec p k j).mp hk).symm.trans ((select_spec p l j).mp hl))
theorem selectors_cover {d a:ℕ} (i:Fin (d+2)) (p:Bool) (j:Shared d):∃k,selectors (a:=a) i p k=some j:=by
  induction i using Fin.cases with
  | zero=>exact ⟨home p j,select_home p j⟩
  | succ i=>induction i using Fin.cases with
    | zero=>exact ⟨Sum.inl (home p j),select_home p j⟩
    | succ i=>exact ⟨Sum.inl (Sum.inl (home p j)),select_home p j⟩
def starts (d a:ℕ) (i:Fin (d+2)):Phases d a i:=
  Fin.cases (motive:=fun i=>Phases d a i) (.job false (jobStart d 1 _))
    (Fin.cases (motive:=fun j=>Phases d a j.succ) (.geom false (.run (withinStart d)))
      (fun _=>.geom false (.run (GridDynamicCrossLoop.gs a)))) i
def rawEnd {d a:ℕ}:RP d a→Option Bool
  | .done b=>some b
  | _=>none
def withinEnd {d a:ℕ}:WP d a→Option Bool
  | .done b=>some b
  | _=>none
def crossEnd {d a:ℕ} {i:Fin d}:CP d a i→Option Bool
  | .done b=>some b
  | _=>none
def ends (d a:ℕ) (i:Fin (d+2)):Phases d a i→Option Bool:=
  Fin.cases (motive:=fun i=>Phases d a i→Option Bool) rawEnd
    (Fin.cases (motive:=fun j=>Phases d a j.succ→Option Bool) withinEnd (fun _=>crossEnd)) i
noncomputable def children (d a:ℕ) (ha:0<a) (i:Fin (d+2)):
    Phases d a i→TM2.Stmt (fun _:Banks d a i=>Bool) (Phases d a i) GridSharedMaster.Reg:=
  Fin.cases (motive:=fun i=>Phases d a i→TM2.Stmt (fun _:Banks d a i=>Bool) (Phases d a i) GridSharedMaster.Reg)
    (rawMachine (a:=a) (raw0 d))
    (Fin.cases (motive:=fun j=>Phases d a j.succ→TM2.Stmt (fun _:Banks d a j.succ=>Bool) (Phases d a j.succ) GridSharedMaster.Reg)
      (withinMachine (a:=a) (within0 d)) (fun j=>crossMachine j ha (cross0 j))) i
theorem child_halt (d a:ℕ) (ha:0<a) (i:Fin (d+2)) (q:Phases d a i) (p:Bool)
    (h:ends d a i q=some p):children d a ha i q=.halt:=by
  induction i using Fin.cases with
  | zero=>
    change rawEnd q=some p at h
    change rawMachine (a:=a) (raw0 d) q=.halt
    cases q <;> simp_all [rawEnd,rawMachine,GridJobIteration.machine]
  | succ i=>induction i using Fin.cases with
    | zero=>
      change withinEnd q=some p at h
      change withinMachine (a:=a) (within0 d) q=.halt
      cases q <;> simp_all [withinEnd,withinMachine,GridDynamicGeomLoop.machine]
    | succ j=>
      change crossEnd (i:=j) q=some p at h
      change crossMachine j ha (cross0 (a:=a) j) q=.halt
      cases q <;> simp_all [crossEnd,crossMachine,GridDynamicCrossLoop.machine]
noncomputable def machine (d a:ℕ) (ha:0<a):Phase d a→TM2.Stmt (fun _:Bank d a=>Bool) (Phase d a) GridSharedMaster.Reg:=
  GridSharedMaster.machine selectors selectors_inj (starts d a) (ends d a) (children d a ha)
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
