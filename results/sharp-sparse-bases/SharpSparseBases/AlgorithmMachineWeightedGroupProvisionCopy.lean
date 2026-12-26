module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionLayout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
variable {d a:ℕ}
def srcWords (src:Source d→List Bool):Fin (S d)→List Bool:=fun i=>src (srcIndex d i)
def copiedPrice (src:Source d→List Bool):ℕ:=LocalRouteCopy.priceFrom (route d) ⟨0,dest_pos d⟩ (srcWords src)

theorem copy_ready (src:Source d→List Bool) (out:List Bool):
    project (copyLayout d a) (owners src (parked out))=LocalRouteCopy.owners (srcWords src) (fun _=>[] ) :=by
  funext k
  change (owners src (parked out) (copySlot k)).map id=_
  rw [List.map_id]
  cases k with
  | source i=>rfl
  | dest i=>simp [copySlot,owners,parked,dest_ne_queue,LocalRouteCopy.owners]
  | work=>rfl

theorem copy_output (src:Source d→List Bool) (out:List Bool):
    project (copyLayout d a) (owners src (copied src (parked out)))=
      LocalRouteCopy.owners (srcWords src) (fun i=>(srcWords src (route d i)).map (maps d i)):=by
  funext k
  change (owners src (copied src (parked out)) (copySlot k)).map id=_
  rw [List.map_id]
  cases k with
  | source i=>rfl
  | dest i=>simp [copySlot,owners,copied_at,srcWords,route,maps,LocalRouteCopy.owners]
  | work=>rfl

theorem copy_run (ha:0<a) (src:Source d→List Bool) (out:List Bool):
    Ticks (TM2.step (machine d a ha)) (copiedPrice src) (input src out)
      ⟨some .seed,none,owners src (copied src (parked out))⟩:=by
  have h:=MappedRouteCopy.encoded_from (route d) (maps d) ⟨0,dest_pos d⟩ (srcWords src) (fun _=>[]) none
  have he:(fun j:Fin (D d)=>if (0:ℕ)≤j.val then (srcWords src (route d j)).map (maps d j)++[] else [])=
      fun j=>(srcWords src (route d j)).map (maps d j):=by simp
  rw [he] at h
  apply exact_handoff (copyLayout d a) Phase.copy (fun _=>.seed)
    (MappedRouteCopy.machine (route d) (maps d)) (machine d a ha) (fun _=>rfl) h
  · refine ⟨?_,rfl,copy_ready src out⟩
    simp [initialPhase,LocalRouteCopy.firstPhase,dest_pos,LocalRouteCopy.cfg,Label]
  · exact copy_output src out
  · intro k hk
    cases k with
    | work=>exact (hk .work rfl).elim
    | source j=>exact (hk (.source ((srcIndex d).symm j)) (by simp [copyLayout,copySlot])).elim
    | group j=>
      exact copied_other src (parked out) j (fun r hr=>hk (.dest ((destIndex d).symm r)) (by simp [copyLayout,copySlot,hr]))

theorem seed_run (ha:0<a) (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool)
    (hL:s seedL=[]) (hK:s seedK=[]) (hT:s seedT=[]) (hTrips:s seedTrips=[]) (hCycle:s seedCycle=[]):
    Ticks (TM2.step (machine d a ha)) 1
      ⟨some .seed,none,owners src s⟩ ⟨some (.run (start d a)),none,owners src (seeded s)⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,owners,seeded,Function.update,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
  funext k
  cases k with
  | group j=>simp only [owners]
             by_cases hl:j=seedL <;> by_cases hk:j=seedK <;> by_cases ht:j=seedT <;>
               by_cases hp:j=seedTrips <;> by_cases hc:j=seedCycle <;>
               simp_all [Function.update,owners,seedL,seedK,seedT,seedTrips,seedCycle,WeightedThresholdMaster.queueOwner]
  | _=>rfl

end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
