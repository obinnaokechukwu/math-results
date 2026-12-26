module
public import SharpSparseBases.AlgorithmMachineGridMasterInitialShape
public import SharpSparseBases.AlgorithmMachineGridInitCommand
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridDynamicOwners GridJobIteration GridSharedScore GridOnline
def stageKind (d a:ℕ) (i:Fin (d+2)):ℕ:=
  Fin.cases 1 (Fin.cases 2 (fun _=>a*2)) i
def embedLocal {d a:ℕ} (i:Fin (d+2)):GridJobIteration.Bank d (stageKind d a i) (stageM d a i)→Banks d a i:=
  Fin.cases (motive:=fun i=>GridJobIteration.Bank d (stageKind d a i) (stageM d a i)→Banks d a i) id
    (Fin.cases (motive:=fun j=>GridJobIteration.Bank d (stageKind d a j.succ) (stageM d a j.succ)→Banks d a j.succ) Sum.inl (fun _ k=>.inl (.inl k))) i
def withinClass' {d:ℕ}:WithinBank d→Option (GridJobIteration.Bank d 2 (1+2*(d+1)))
  | .inl k=>some k
  | .inr _=>none
def crossClass {d a:ℕ}:CrossBank d a→Option (GridJobIteration.Bank d (a*2) (2+a*(d+(d+1))))
  | .inl (.inl k)=>some k
  | _=>none
def classifyLocal {d a:ℕ} (i:Fin (d+2)):Banks d a i→Option (GridJobIteration.Bank d (stageKind d a i) (stageM d a i)):=
  Fin.cases (motive:=fun i=>Banks d a i→Option (GridJobIteration.Bank d (stageKind d a i) (stageM d a i))) some
    (Fin.cases (motive:=fun j=>Banks d a j.succ→Option (GridJobIteration.Bank d (stageKind d a j.succ) (stageM d a j.succ))) 
      withinClass' (fun _=>crossClass)) i
theorem classify_embed {d a:ℕ} (i:Fin (d+2)) (k:GridJobIteration.Bank d (stageKind d a i) (stageM d a i)):
    classifyLocal i (embedLocal i k)=some k:=by
  induction i using Fin.cases with
  | zero=>rfl
  | succ i=>induction i using Fin.cases with
    | zero=>rfl
    | succ i=>rfl
theorem classify_some {d a:ℕ} (i:Fin (d+2)) (k:Banks d a i)
    (v:GridJobIteration.Bank d (stageKind d a i) (stageM d a i)) (h:classifyLocal i k=some v): k=embedLocal i v:=by
  induction i using Fin.cases with
  | zero=>exact Option.some.inj h
  | succ i=>induction i using Fin.cases with
    | zero=>
      change withinClass' k=some v at h
      change k=Sum.inl v
      cases k with
      | inl k=>exact congrArg Sum.inl (Option.some.inj h)
      | inr k=>cases h
    | succ i=>
      change crossClass k=some v at h
      change k=Sum.inl (Sum.inl v)
      cases k with
      | inr k=>cases h
      | inl k=>cases k with
        | inl k=>exact congrArg (fun x=>Sum.inl (Sum.inl x)) (Option.some.inj h)
        | inr k=>cases h
theorem rawInitLocal_shared {d J M:ℕ} (w:ℕ) (r:Fin M→ℕ) (j:Shared d):
    rawInitLocal w r (@home d J M false j)=[]:=by cases j <;> rfl
theorem rawInitLocal_exact {d J M:ℕ} (w B RT:ℕ) (rad:Fin (K d)→ℕ) (data:List Bool)
    (sup:Fin d→List ℕ) (r:Fin M→ℕ) (k:GridJobIteration.Bank d J M):
    (if GridSharedScore.select false k=none then
        GridJobIteration.owners false (cycleOwners (J:=J) w B RT zero rad data sup r 0)
          (LocalOdometer.initialState r).2 k else [])=rawInitLocal w r k:=by
  split
  · exact nonshared_init w B RT rad data sup r k ‹_›
  · rename_i h
    cases e:GridSharedScore.select false k with
    | none=>exact False.elim (h e)
    | some j=>rw [←(select_spec false k j).mp e,rawInitLocal_shared]
theorem localInitial_exact {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ) (data:List Bool) (sup:Fin d→List ℕ)
    (i:Fin (d+2)) (k:Banks d a i):
    localInitial b R N a w B RT rad data sup i k=
      match classifyLocal i k with | none=>[] | some v=>rawInitLocal w (stageRadix b R N a i) v:=by
  induction i using Fin.cases with
  | zero=>exact rawInitLocal_exact w B RT rad data sup _ k
  | succ i=>induction i using Fin.cases with
    | zero=>cases k with
      | inl k=>exact rawInitLocal_exact w B RT rad data sup _ k
      | inr k=>
        change (if withinSelect false (.inr k)=none then GridGeometryAlias.owners (d:=d) (J:=2) (fun _=>[]) GridGeometryAlias.withinWhich (fun _=>[]) (.inr k) else [])=[]
        simp [withinSelect,GridGeometryAlias.owners]
    | succ i=>cases k with
      | inl k=>cases k with
        | inl k=>exact rawInitLocal_exact w B RT rad data sup _ k
        | inr k=>
          change (if crossSelect false (.inl (.inr k))=none then GridGeometryAlias.owners (d:=d) (J:=a*2) (fun _=>[]) (GridGeometryAlias.crossWhich i) (fun _=>[]) (.inr k) else [])=[]
          simp [crossSelect,GridGeometryAlias.owners]
      | inr k=>rfl
def RawTarget (M:ℕ):Type:=Bool⊕Fin M
def rawTarget {d J M:ℕ}:RawTarget M→GridJobIteration.Bank d J M
  | .inl p=>wordBank p
  | .inr j=>highBank j
theorem rawTarget_inj {d J M:ℕ}:Function.Injective (@rawTarget d J M):=by
  intro x y h;cases x <;> cases y <;> simp_all [rawTarget,wordBank,highBank,GridJobScoreJoin.countBank] <;> congr
theorem rawInitLocal_other {d J M:ℕ} (w:ℕ) (r:Fin M→ℕ) (k:GridJobIteration.Bank d J M)
    (h:∀ x,k≠rawTarget x):rawInitLocal w r k=[]:=by
  cases k with
  | inr k=>cases k with
    | inl i=>exact False.elim (h (.inr i) rfl)
    | inr k=>rfl
  | inl k=>cases k with
    | inr k=>rfl
    | inl k=>cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>cases k with
          | inl k=>rfl
          | inr k=>cases k with
            | work=>rfl
            | word p=>exact False.elim (h (.inl p) rfl)
theorem rawInitLocal_word {d J M:ℕ} (w:ℕ) (r:Fin M→ℕ) (p:Bool):
    rawInitLocal (d:=d) (J:=J) w r (wordBank p)=bits w 0:=rfl
theorem rawInitLocal_high {d J M:ℕ} (w:ℕ) (r:Fin M→ℕ) (j:Fin M):
    rawInitLocal (d:=d) (J:=J) w r (highBank j)=RowLookup.tokens (r j-1):=rfl
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
