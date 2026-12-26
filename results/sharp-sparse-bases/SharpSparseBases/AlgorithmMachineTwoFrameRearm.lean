module
public import SharpSparseBases.AlgorithmMachineTwoTableJob
public import SharpSparseBases.AlgorithmMachineLocalRouteDrain

/-! Physical rearming of the fixed h2 job frame. The original table,
selected prefix, and growing job stream are kept owners. Every
other finite scratch owner is drained by charged steps, then copied
from the retained template or the appropriate actual unary loop rank.
No host-level reset is used. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameRearm
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev JobBank:=TwoTableJob.Bank
def outBank : JobBank:=.job (.inr (.writer none))
def kept (j:JobBank):Bool:=decide (j=.table ∨ j=.prefix ∨ j=outBank)
abbrev Scratch:Type:={j:JobBank // kept j=false}
instance: Fintype Scratch :=inferInstance
abbrev Source:=Scratch ⊕ Fin 3
abbrev D:=Fintype.card Scratch
abbrev S:=Fintype.card Source
noncomputable def scratchEquiv : Scratch≃Fin D:=Fintype.equivFin Scratch
noncomputable def sourceEquiv : Source≃Fin S:=Fintype.equivFin Source
inductive Bank | job (j:JobBank) | template (j:Scratch) | rank (j:Fin 3) | work deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | drain (p:LocalRouteDrain.Phase D) | copy (p:LocalRouteCopy.Phase D) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def targetIndex (side:Bool):JobBank:=.job (.inl (.inr (.inl (side,.rank .index))))
def route (pair:Bool) (j:Scratch):Source :=
  if j.val=.index false then .inr (if pair then 1 else 0)
  else if pair && decide (j.val=.index true) then .inr 0
  else if j.val=targetIndex false then .inr 2
  else if pair && decide (j.val=targetIndex true) then .inr 2
  else .inl j
noncomputable def routeFin (pair:Bool) (i:Fin D):Fin S :=
  sourceEquiv (route pair (scratchEquiv.symm i))
def sourceSlot : Source→Bank | .inl j=>.template j | .inr j=>.rank j
theorem sourceSlot_inj:Function.Injective sourceSlot:=by
  intro a b h;cases a <;> cases b <;> simp_all [sourceSlot]
noncomputable def slot : LocalRouteCopy.Bank S D→Bank
  | .source i=>sourceSlot (sourceEquiv.symm i)
  | .dest i=>.job (scratchEquiv.symm i).val
  | .work=>.work
noncomputable def layout:Layout (LocalRouteCopy.Alphabet (S:=S) (D:=D)) Alphabet :=
  ⟨⟨slot,by
    intro a b h
    cases a with
    | source a=>
      cases b with
      | source b=>exact congrArg LocalRouteCopy.Bank.source (sourceEquiv.symm.injective (sourceSlot_inj h))
      | dest b=>
        change sourceSlot (sourceEquiv.symm a)=Bank.job (scratchEquiv.symm b).val at h
        generalize sourceEquiv.symm a=q at h
        cases q <;> cases h
      | work=>
        change sourceSlot (sourceEquiv.symm a)=Bank.work at h
        generalize sourceEquiv.symm a=q at h
        cases q <;> cases h
    | dest a=>
      cases b with
      | source b=>
        change Bank.job (scratchEquiv.symm a).val=sourceSlot (sourceEquiv.symm b) at h
        generalize sourceEquiv.symm b=q at h
        cases q <;> cases h
      | dest b=>exact congrArg LocalRouteCopy.Bank.dest (scratchEquiv.symm.injective (Subtype.ext (Bank.job.inj h)))
      | work=>cases h
    | work=>cases b with
      | source b=>
        change Bank.work=sourceSlot (sourceEquiv.symm b) at h
        generalize sourceEquiv.symm b=q at h
        cases q <;> cases h
      | dest b=>cases h
      | work=>rfl⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (pair:Bool):Phase→Stmt
  | .drain p=>relocate layout Phase.drain (fun _=>.copy (LocalRouteCopy.firstPhase D))
      (LocalRouteDrain.machine (S:=S) p)
  | .copy p=>relocate layout Phase.copy (fun _=>.done) (LocalRouteCopy.machine (routeFin pair) p)
  | .done=>.halt
def owners (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):Bank→List Bool
  | .job j=>job j | .template j=>template j | .rank j=>rank j | .work=>[]
def sourceWords (template:Scratch→List Bool) (rank:Fin 3→List Bool):Source→List Bool
  | .inl j=>template j | .inr j=>rank j
def clean (job:JobBank→List Bool):JobBank→List Bool:=
  fun j=>if kept j then job j else []
def refill (pair:Bool) (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):JobBank→List Bool:=
  fun j=>if h:kept j=false then sourceWords template rank (route pair ⟨j,h⟩) else job j

theorem nonempty_scratch:0<D:=by
  have h:Nonempty Scratch:=⟨⟨.saved,by decide⟩⟩
  exact Fintype.card_pos

theorem stack_calls (pair:Bool) (p:Phase):stackCalls (machine pair p)≤3:=by
  cases p with
  | drain p=>rw [machine,relocate_calls];exact (LocalRouteDrain.stack_calls (S:=S) p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls (routeFin pair) p
  | done=>decide +revert

theorem projection (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):
    project layout (owners job template rank)=
      LocalRouteCopy.owners (fun i=>sourceWords template rank (sourceEquiv.symm i))
        (fun i=>job (scratchEquiv.symm i).val) :=by
  funext q
  cases q with
  | source i=>
    cases h:sourceEquiv.symm i <;> simp [project,layout,slot,sourceSlot,h,owners,sourceWords,LocalRouteCopy.owners]
  | dest i=>simp [project,layout,slot,owners,LocalRouteCopy.owners]
  | work=>rfl

theorem outside_frame (job job':JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool)
    (h:∀ j,kept j=true→job' j=job j):
    ∀ q,(∀ k,q≠layout.slot k) → owners job' template rank q=owners job template rank q :=by
  intro q hq
  cases q with
  | template _ | rank _ | work=>rfl
  | job j=>
    by_cases hj:kept j=false
    · exfalso;apply hq (.dest (scratchEquiv ⟨j,hj⟩))
      change Bank.job j=slot (.dest (scratchEquiv ⟨j,hj⟩))
      simp [slot]
    · exact h j (by cases hh:kept j <;> simp_all)

noncomputable def drainPrice (job:JobBank→List Bool):ℕ :=
  LocalRouteDrain.priceFrom ⟨0,nonempty_scratch⟩ (fun i=>job (scratchEquiv.symm i).val)
noncomputable def copyPrice (pair:Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):ℕ :=
  LocalRouteCopy.priceFrom (routeFin pair) ⟨0,nonempty_scratch⟩ (fun i=>sourceWords template rank (sourceEquiv.symm i))

theorem drain_run (pair:Bool) (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):
    Ticks (TM2.step (machine pair)) (drainPrice job)
      ⟨some (.drain (LocalRouteDrain.first D)),none,owners job template rank⟩
      ⟨some (.copy (LocalRouteCopy.firstPhase D)),none,owners (clean job) template rank⟩:=by
  let i:Fin D:=⟨0,nonempty_scratch⟩
  let src:Fin S→List Bool:=fun j=>sourceWords template rank (sourceEquiv.symm j)
  let dst:Fin D→List Bool:=fun j=>job (scratchEquiv.symm j).val
  have h:=LocalRouteDrain.encoded_from i src dst none
  have hs:LocalRouteDrain.first D=.clear i:=by simp [LocalRouteDrain.first,nonempty_scratch,i]
  have hR:Related layout Phase.drain (fun _=>.copy (LocalRouteCopy.firstPhase D))
      (LocalRouteDrain.cfg (some (.clear i)) none src dst)
      ⟨some (.drain (LocalRouteDrain.first D)),none,owners job template rank⟩:=by
    refine ⟨by rw [hs];rfl,rfl,?_⟩;exact projection job template rank
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout Phase.drain (fun _=>.copy (LocalRouteCopy.firstPhase D))
      (LocalRouteDrain.machine (S:=S)) (machine pair) (fun _=>rfl) h hR
  have he:u=owners (clean job) template rank:=by
    funext q
    by_cases hq:∃ k,q=layout.slot k
    · obtain ⟨k,rfl⟩:=hq
      have h₁:=congrFun huv k
      have h₂:=congrFun (projection (clean job) template rank) k
      change (u (slot k)).map id=_ at h₁
      change ((owners (clean job) template rank (slot k))).map id=_ at h₂
      rw [List.map_id] at h₁ h₂
      change u (slot k)=owners _ template rank (slot k)
      rw [h₁,h₂]
      cases k with
      | source k=>rfl
      | dest k=>simp [LocalRouteCopy.owners,i,clean,(scratchEquiv.symm k).property]
      | work=>rfl
    · rw [huf _ (fun k e=>hq ⟨k,e⟩)]
      exact (outside_frame job (clean job) template rank (by intro j hj;simp [clean,hj]) q (fun k e=>hq ⟨k,e⟩)).symm
  subst u;exact hu

theorem copy_run (pair:Bool) (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):
    Ticks (TM2.step (machine pair)) (copyPrice pair template rank)
      ⟨some (.copy (LocalRouteCopy.firstPhase D)),none,owners (clean job) template rank⟩
      ⟨some .done,none,owners (refill pair job template rank) template rank⟩:=by
  let i:Fin D:=⟨0,nonempty_scratch⟩
  let src:Fin S→List Bool:=fun j=>sourceWords template rank (sourceEquiv.symm j)
  let dst:Fin D→List Bool:=fun j=>clean job (scratchEquiv.symm j).val
  have h:=LocalRouteCopy.encoded_from (routeFin pair) i src dst none
  have hs:LocalRouteCopy.firstPhase D=.copy i .take:=by simp [LocalRouteCopy.firstPhase,nonempty_scratch,i]
  have hR:Related layout Phase.copy (fun _=>.done)
      (LocalRouteCopy.cfg (some (.copy i .take)) none src dst)
      ⟨some (.copy (LocalRouteCopy.firstPhase D)),none,owners (clean job) template rank⟩:=by
    refine ⟨by rw [hs];rfl,rfl,?_⟩;exact projection (clean job) template rank
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout Phase.copy (fun _=>.done)
      (LocalRouteCopy.machine (routeFin pair)) (machine pair) (fun _=>rfl) h hR
  have he:u=owners (refill pair job template rank) template rank:=by
    funext q
    by_cases hq:∃ k,q=layout.slot k
    · obtain ⟨k,rfl⟩:=hq
      have h₁:=congrFun huv k
      have h₂:=congrFun (projection (refill pair job template rank) template rank) k
      change (u (slot k)).map id=_ at h₁
      change (owners (refill pair job template rank) template rank (slot k)).map id=_ at h₂
      rw [List.map_id] at h₁ h₂
      change u (slot k)=owners _ template rank (slot k)
      rw [h₁,h₂]
      cases k with
      | source k=>rfl
      | dest k=>
        have hk:kept (scratchEquiv.symm k).val=false:=(scratchEquiv.symm k).property
        simp [LocalRouteCopy.owners,i,refill,hk,src,dst,clean,routeFin]
      | work=>rfl
    · rw [huf _ (fun k e=>hq ⟨k,e⟩)]
      exact (outside_frame (clean job) (refill pair job template rank) template rank
        (by intro j hj;simp [refill,clean,hj]) q (fun k e=>hq ⟨k,e⟩)).symm
  subst u;exact hu

theorem encoded_rearm (pair:Bool) (job:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool):
    Ticks (TM2.step (machine pair)) (drainPrice job+copyPrice pair template rank+1)
      ⟨some (.drain (LocalRouteDrain.first D)),none,owners job template rank⟩
      ⟨none,none,owners (refill pair job template rank) template rank⟩:=by
  exact ticks_join (ticks_join (drain_run pair job template rank) (copy_run pair job template rank)) (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoFrameRearm
