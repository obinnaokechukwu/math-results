module
public import SharpSparseBases.AlgorithmMachineClassRawHandoff
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawHandoff
open Turing StackLinker
variable {d:ℕ}
def reversed (sizes:Fin (H d)→ℕ):Fin (H d)→ℕ:=fun i=>sizes i.rev
def freshTarget (target:ℕ):ClassRawQuery.Bank (H d)→List Bool
  | .target=>LevelMatch.tok target | _=>[]

theorem aux_project (sizes:Fin (H d)→ℕ) (w target:ℕ) (requests:List Recount.Request) (residual:List Bool)
    (z:RawGlobalReady.Bank d→List Bool) (scratch:ClassRawQuery.Bank (H d)→List Bool)
    (hScratch:scratch=freshTarget target)
    (hSizes:∀i,z (.ready (.raw (RawSmallPrep.maskSlot (.axis i))))=List.replicate (sizes i) true)
    (hRad:∀i,z (.ready (.raw (RawSmallPrep.maskSlot (.radix i))))=List.replicate (sizes i-1) false)
    (hUnit:z (.ready (RawAuxiliaryReady.costSlot .unit))=bits w 1)
    (hInc:z (RawGlobalReady.trialSlot true .incidence)=Recount.recountWire requests)
    (hRes:z (RawGlobalReady.trialSlot true .residual)=residual)
    (hZero:z (RawGlobalReady.trialSlot true .zeroNum)=bits w 0)
    (hCount:z (RawGlobalReady.trialSlot true .zeroCount)=bits w 0):
    project (auxLayout d) (Sum.elim z scratch)=(ClassRawQuery.input (reversed sizes) w target requests residual).stk:=by
  subst scratch
  funext k
  change List.map id _=_
  rw [List.map_id]
  cases k with
  | axis i=>exact hSizes i.rev
  | radix i=>exact hRad i.rev
  | unit=>exact hUnit
  | static f=>cases f <;> first | exact hInc | exact hRes | exact hZero | exact hCount | rfl
  | _=>rfl

theorem rat_project (sizes:Fin (H d)→ℕ) (w target:ℕ) (requests:List Recount.Request) (residual:List Bool)
    (z:RawRationalGlobal.Bank d→List Bool) (scratch:ClassRawQuery.Bank (H d)→List Bool)
    (hScratch:scratch=freshTarget target)
    (hSizes:∀i,z (.ready (.raw (RawRationalInput.maskSlot (.axis i))))=List.replicate (sizes i) true)
    (hRad:∀i,z (.ready (.raw (RawRationalInput.maskSlot (.radix i))))=List.replicate (sizes i-1) false)
    (hUnit:z (.ready (RawRationalReady.costSlot .unit))=bits w 1)
    (hInc:z (RawRationalGlobal.trialSlot true .incidence)=Recount.recountWire requests)
    (hRes:z (RawRationalGlobal.trialSlot true .residual)=residual)
    (hZero:z (RawRationalGlobal.trialSlot true .zeroNum)=bits w 0)
    (hCount:z (RawRationalGlobal.trialSlot true .zeroCount)=bits w 0):
    project (ratLayout d) (Sum.elim z scratch)=(ClassRawQuery.input (reversed sizes) w target requests residual).stk:=by
  subst scratch
  funext k
  change List.map id _=_
  rw [List.map_id]
  cases k with
  | axis i=>exact hSizes i.rev
  | radix i=>exact hRad i.rev
  | unit=>exact hUnit
  | static f=>cases f <;> first | exact hInc | exact hRes | exact hZero | exact hCount | rfl
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.ClassRawHandoff
