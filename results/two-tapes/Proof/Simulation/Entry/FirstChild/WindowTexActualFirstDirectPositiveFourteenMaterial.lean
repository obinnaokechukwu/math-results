module
public import WindowTexOriginalActualLaterDirectDonorAndOriginalParentExit
public import WindowTexActualParentDonorExitProtectedVisitsMaterial
public import WindowTexOriginalFirstDirectActuallyEntersBc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original corrected donor and original parent header exit, then
actual retained right-guide to Bc. All fourteen finite modes and
all paid ownership derive from the actual three native inputs. -/
theorem texActualFirstDirectPositiveFourteenMaterial {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (_hr : 0<r)
    (home live low high originalLast guide : Fin (r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Bp Bc : Int) (s e : Nat) (sPos : 0<s) (pos : 0<e)
    (atD : c.headB=Bp+Int.ofNat s) (span : c.headB≤Bc-1)
    (homeChart : ∀ z,Bp≤z → z≤c.headB → home (c.tapeB z)=decide (z=Bp))
    (corrected : ∀ i<e,let w := c.tapeB (Bp+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (header : ∀ i<s,originalLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB grantA : Int → Prop) (park : ownsA c.headA)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (Bp+Int.ofNat i))
    (corridor : ∀ z,Bp≤z → z≤c.headB → ownsB z)
    (headerLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (rightLease : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (atBc : ownsB Bc) :
    let H := texChildHeaderPackedWriter hh
    let donor := fun w : Fin (2*TexOriginalDirectDonorA p h) =>
      texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
    let seek := texOriginalWritebackParkedBLeftTable (a:=2*TexOriginalDirectDonorA p h) home
    let copy := texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
    let back := unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
    let author := phaseSpliceTable copy back (1 : Fin 2) (0 : Fin 4)
    let load := phaseSpliceTable seek author (1 : Fin 2) (phaseSpliceOldMode 4 (0 : Fin 2))
    let origin := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    let parent := phaseSpliceTable load (unaryBHeaderExitTable originalLast)
      (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3 : Fin 4))) (0 : Fin 2)
    let pTime := (s+1)+(e+(e+e))+s
    let pEnd := phaseSpliceNewMode 8 (1 : Fin 2)
    let arm := texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let mark := phaseSpliceTable parent arm pEnd (0:Fin 4)
    let aTime := ((Bc-1)-c.headB).toNat+1+1
    let aEnd := phaseSpliceNewMode 10 (3:Fin 4)
    let U:=run mark (phaseSpliceOldCfg 4 origin)
    let z:=U (pTime+aTime)
    (∀ t<pTime+aTime,(U t).state≠aEnd) ∧ z.state=aEnd ∧ z.headA=c.headA ∧ z.headB=Bc ∧ z.tapeB=c.tapeB ∧
    (∀ i<e,let w:=donor (z.tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ w,texActualDonorProtectedMaterial hp hh (z.tapeA w)=texActualDonorProtectedMaterial hp hh (c.tapeA w)) ∧
    ∀ t≤pTime+aTime,ownsA (U t).headA ∧ ownsB (U t).headB := by
  intro H donor seek copy back author load origin parent pTime pEnd arm mark aTime aEnd U z
  let q:=run parent origin pTime
  obtain ⟨_,pFirst,pAt,pToken,_,_,_⟩:=
    texOriginalActualLaterDirectDonorAndOriginalParentExit hp hh home live low high c entry Bp s e pos
      atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor sPos originalLast header headerLease
  obtain ⟨protectA,pVisits⟩:=texActualParentDonorExitProtectedVisitsMaterial hp hh home live low high c entry Bp s e pos
    atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor sPos originalLast header headerLease
  let x0:=phaseSpliceView (0:Fin 2) q
  have zA : x0.headA=c.headA := by change q.headA=c.headA; exact congrArg Configuration.headA pAt
  have zB : x0.headB=c.headB := by change q.headB=c.headB; exact congrArg Configuration.headB pAt
  have zTapeB : x0.tapeB=c.tapeB := by change q.tapeB=c.tapeB; exact congrArg Configuration.tapeB pAt
  have zChart (w : Int) (lo : c.headB≤w) (hi : w≤Bc-1) : guide (x0.tapeB w)=decide (w=Bc-1) := by
    rw [zTapeB]
    exact rightChart w lo hi
  have reached:=texOriginalFirstDirectActuallyEntersBc guide x0 rfl c.headB Bc zB span zChart ownsA ownsB
    (zA.symm ▸ park) rightLease atBc
  let a:=run arm (phaseSpliceOldCfg 2 x0) aTime
  have aState : a.state=3 := congrArg Configuration.state reached.2.1
  have aA : a.headA=c.headA := (congrArg Configuration.headA reached.2.1).trans zA
  have aB : a.headB=Bc := congrArg Configuration.headB reached.2.1
  have aTapeA : a.tapeA=q.tapeA := by
    change a.tapeA=x0.tapeA
    exact congrArg Configuration.tapeA reached.2.1
  have aTapeB : a.tapeB=c.tapeB := (congrArg Configuration.tapeB reached.2.1).trans zTapeB
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst parent arm pEnd (0:Fin 4) origin pTime
    (congrArg Configuration.state pAt) pFirst
  have init : phaseSpliceView (0:Fin 4) q=phaseSpliceOldCfg 2 x0 := rfl
  have armPart (i : Nat) (hi : 0<i) : U (pTime+i)=phaseSpliceNewCfg 10 (run arm (phaseSpliceOldCfg 2 x0) i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega,init] at h
    exact h
  have markAt : U (pTime+aTime)=phaseSpliceNewCfg 10 a := armPart _ (by dsimp [aTime]; omega)
  have markFirst (t : Nat) (cap : t<pTime+aTime) : (U t).state≠aEnd := by
    intro eq
    by_cases h:t≤pTime
    · have before : U t=phaseSpliceOldCfg 4 (run parent origin t) := pre t h
      rw [before] at eq
      have val:=congrArg Fin.val eq
      change (run parent origin t).state.val=10+3 at val
      have fit:=(run parent origin t).state.isLt
      omega
    · let i:=t-pTime
      have time:pTime+i=t := by dsimp [i]; omega
      have eqi:=armPart i (by dsimp [i]; omega)
      rw [time] at eqi
      rw [eqi] at eq
      exact reached.1 i (by dsimp [i] at *; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  have final : z=phaseSpliceNewCfg 10 a := markAt
  refine ⟨markFirst,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]; exact congrArg (phaseSpliceNewMode 10) aState
  · rw [final]; exact aA
  · rw [final]; exact aB
  · rw [final]; exact aTapeB
  · intro i hi
    rw [final]
    change H.token (donor (a.tapeA (c.headA+Int.ofNat i)))=true ∧
      H.first (donor (a.tapeA (c.headA+Int.ofNat i)))=decide (i=0) ∧
      H.last (donor (a.tapeA (c.headA+Int.ofNat i)))=decide (i+1=e)
    rw [aTapeA]; exact pToken i hi
  · intro w
    rw [final]
    change texActualDonorProtectedMaterial hp hh (a.tapeA w)=_
    rw [aTapeA]
    exact protectA w
  · intro t ht
    by_cases before:t≤pTime
    · have eq : U t=phaseSpliceOldCfg 4 (run parent origin t) := pre t before
      rw [eq]; exact pVisits t before
    · let i:=t-pTime
      have hi:0<i:=by dsimp [i]; omega
      have fit:i≤aTime:=by dsimp [i]; omega
      have eq:=armPart i hi
      rw [show pTime+i=t by omega] at eq
      rw [eq]; exact reached.2.2 i fit

end TwoTapes.Physical.Preparation
