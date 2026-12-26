module
public import WindowTexActualEnlargedPlacementPrimitiveChronologyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine original q145 first-hit mount of the native
expanded primitive placement. Exact prefix is old Fin146;
local placement consumes its first producing row on the next
paid tick. This derives the actual numeric producer ranges
in the original expanded selected host. -/
theorem texActualEnlargedPlacementAfter146ChronologyMaterial {a b : Nat}
    (old : Table 146 a b) (c : Configuration 146 a b) (cut n L m : Nat)
    (mp : 0<m) (fits : m≤L)
    (hit : (run old c cut).state=phaseSpliceNewMode 144 (1:Fin 2))
    (first : ∀ t<cut,(run old c t).state≠phaseSpliceNewMode 144 (1:Fin 2))
    (longLo longHi shortLo shortHi : Fin a→Bool) :
    let x:=run old c cut
    (∀ i<L,let w:=x.tapeA (x.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) →
    (∀ i<m,let w:=x.tapeA (x.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) →
    let P:=texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi
    let T:=phaseSpliceTable old P (phaseSpliceNewMode 144 (1:Fin 2)) ⟨0,by omega⟩
    let R:=run T (phaseSpliceOldCfg (18+4*(n+1)) c)
    let start:=cut+(4*(L+L)+1)
    let W:=x.headB+Int.ofNat (4*L+1)
    (∀ t≤start,(R t).state.val<146+18) ∧
    (∀ j≤n,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headA=x.headA+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      shortLo ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      (R (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤n,∀ i<m,let v:=(R (start+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) := by
  intro x long short P T R start W
  let seed:=phaseSpliceView (⟨0,by omega⟩ : Fin (18+4*(n+1))) x
  let d:=4*(L+L)+1
  have localChron:=texActualEnlargedPlacementPrimitiveChronologyMaterial n L m mp fits longLo longHi shortLo shortHi x.tapeA x.tapeB x.headA x.headB long short
  have replay:=runPhaseSpliceAtFirst old P (phaseSpliceNewMode 144 (1:Fin 2)) (⟨0,by omega⟩ : Fin (18+4*(n+1))) c cut hit first
  have before (t : Nat) (ht : t≤cut) : R t=phaseSpliceOldCfg (18+4*(n+1)) (run old c t) := replay.1 t ht
  have after (t : Nat) (ht : 0<t) : R (cut+t)=phaseSpliceNewCfg 146 (run P seed t) := by
    have h:=replay.2 (t-1)
    rw [show t-1+1=t by omega] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases early : t≤cut
    · rw [before t early]
      change (run old c t).state.val<146+18
      have cap:=(run old c t).state.isLt
      omega
    · let i:=t-cut
      have time : t=cut+i := by dsimp [i]; omega
      have bound : i≤d := by dsimp [i,d,start] at *; omega
      rw [time,after i (by dsimp [i]; omega)]
      change 146+(run P seed i).state.val<146+18
      have h : (run P seed i).state.val<18 := localChron.1 i bound
      omega
  · intro j hj i hi t
    let z:=d+j*(m+m)+i
    have date : t=cut+z := by dsimp [t,z,d,start]; omega
    have outDate : t+1=cut+(z+1) := by rw [date,Nat.add_assoc]
    have zPos : 0<z := by dsimp [z,d]; omega
    obtain ⟨aPose,bPose,low,st⟩:=localChron.2.1 j hj i hi
    have current : R t=phaseSpliceNewCfg 146 (run P seed z) := by rw [date,after z zPos]
    have produced : R (t+1)=phaseSpliceNewCfg 146 (run P seed (z+1)) := by rw [outDate,after (z+1) (by omega)]
    rw [current,produced]
    refine ⟨aPose,bPose,low,?_⟩
    change 146+(run P seed (z+1)).state.val=_
    have h : (run P seed (z+1)).state.val=18+4*j+(if i+1=m then 1 else 0) := st
    rw [h]
    omega
  · intro j hj i hi v
    have date : start+j*(m+m)+m+i+1=cut+(d+j*(m+m)+m+i+1) := by dsimp [start,d]; omega
    change 146+18+4*j+2≤(R (start+j*(m+m)+m+i+1)).state.val ∧
      (R (start+j*(m+m)+m+i+1)).state.val≤146+18+4*j+3
    rw [date,after _ (by omega)]
    have h : 18+4*j+2≤(run P seed (d+j*(m+m)+m+i+1)).state.val ∧
      (run P seed (d+j*(m+m)+m+i+1)).state.val≤18+4*j+3 := localChron.2.2.1 j hj i hi
    change 146+18+4*j+2≤146+(run P seed (d+j*(m+m)+m+i+1)).state.val ∧
      146+(run P seed (d+j*(m+m)+m+i+1)).state.val≤146+18+4*j+3
    exact ⟨by omega,by omega⟩

end TwoTapes.Physical.Preparation
