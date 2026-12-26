module
public import WindowTexOriginalActualLaterDirectDonorFromStationary
public import WindowUnaryBHeaderExit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The corrected e donor copy and the original parental s-header
exit are two different physical banks. Starting at the actual D,
the first returns Aj/Bp; the second advances B to D using the
unchanged original words, leaving the real new A donor in place. -/
theorem texOriginalActualLaterDirectDonorAndOriginalParentExit {p h b : Nat}
    (hp : 0<p) (hh : 0<h) (home live low high : Fin b → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) b) (entry : c.state=0)
    (Bp : Int) (s e : Nat) (pos : 0<e) (atD : c.headB=Bp+Int.ofNat s)
    (homeChart : ∀ z,Bp≤z → z≤c.headB → home (c.tapeB z)=decide (z=Bp))
    (corrected : ∀ i<e,let w := c.tapeB (Bp+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (ownsA ownsB grantA : Int → Prop) (park : ownsA c.headA)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (Bp+Int.ofNat i))
    (corridor : ∀ z,Bp≤z → z≤c.headB → ownsB z)
    (sPos : 0<s) (originalLast : Fin b → Bool)
    (header : ∀ i<s,originalLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (headerLease : ∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter hh
    let donor := fun w : Fin (2*TexOriginalDirectDonorA p h) =>
      texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
    let seek := texOriginalWritebackParkedBLeftTable (a:=2*TexOriginalDirectDonorA p h) home
    let copy := texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
    let back := unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
    let author := phaseSpliceTable copy back (1 : Fin 2) (0 : Fin 4)
    let T := phaseSpliceTable seek author (1 : Fin 2) (phaseSpliceOldMode 4 (0 : Fin 2))
    let R := run T (phaseSpliceOldCfg 6 c)
    let paid := (s+1)+(e+(e+e))
    let out := R paid
    let done := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3 : Fin 4))

    let exit := unaryBHeaderExitTable (a:=2*TexOriginalDirectDonorA p h) originalLast
    let X := run (phaseSpliceTable T exit done (0 : Fin 2)) (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c))
    let total := paid+s
    let last := phaseSpliceNewMode 8 (1 : Fin 2)
    (∀ t≤paid,X t=phaseSpliceOldCfg 2 (R t)) ∧
    (∀ t<total,(X t).state≠last) ∧
    X total=⟨last,out.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    (∀ i<e,let w := donor ((X total).tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) ((X total).tapeA z)=
      stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,H.preserved (donor ((X total).tapeA z))=H.preserved (donor (c.tapeA z))) ∧
    ∀ z,(X total).tapeA z≠c.tapeA z → grantA z := by
  intro H donor seek copy back author T R paid out done exit X total last
  obtain ⟨early,hit,atA,atB,tapeB,letter,marker,body,write⟩ :=
    texOriginalActualLaterDirectDonorFromStationary hp hh home live low high c entry Bp s e pos
      atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor
  let x := phaseSpliceView (0 : Fin 2) out
  have bChart (i : Nat) (h : i<s) :
      originalLast (x.tapeB (x.headB+Int.ofNat i))=decide (i+1=s) := by
    change originalLast (out.tapeB (out.headB+Int.ofNat i))=_
    rw [atB,tapeB]
    exact header i h
  have aOwn : ownsA x.headA := atA.symm ▸ park
  have bOwn (i : Nat) (h : i≤s) : ownsB (x.headB+Int.ofNat i) := by
    change ownsB (out.headB+Int.ofNat i)
    rw [atB]
    exact headerLease i h
  obtain ⟨frames,proper,_⟩ := unaryBHeaderExitMeasured originalLast x s sPos rfl bChart
    ownsA ownsB aOwn bOwn
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst T exit done (0 : Fin 2) (phaseSpliceOldCfg 6 c)
    paid hit early
  have after (i : Nat) (pos : 0<i) : X (paid+i)=phaseSpliceNewCfg 8 (run exit x i) := by
    have h := post (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have endpoint : X total=⟨last,out.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change X (paid+s)=_
    have f := frames s (Nat.le_refl _)
    let z := run exit x s
    have zm : z.state=1 := f.1.trans (ite_eq_left rfl)
    have za : z.headA=x.headA := f.2.1
    have zb : z.headB=x.headB+Int.ofNat s := f.2.2.1
    have zA : z.tapeA=x.tapeA := f.2.2.2.1
    have zB : z.tapeB=x.tapeB := f.2.2.2.2.1
    have row : run exit x s=⟨1,x.tapeA,x.tapeB,x.headA,x.headB+Int.ofNat s⟩ := by
      have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
      change z=_
      calc
        z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := eta
        _=_ := by rw [zm,za,zb,zA,zB]
    rw [after s sPos,row]
    change (⟨last,out.tapeA,out.tapeB,out.headA,out.headB+Int.ofNat s⟩ :
      Configuration 10 (2*TexOriginalDirectDonorA p h) b)=_
    rw [atA,atB,tapeB,atD]
  refine ⟨pre,?_,endpoint,?_,?_,?_,?_⟩
  · intro t cap bad
    by_cases h : t≤paid
    · have before : X t=phaseSpliceOldCfg 2 (R t) := pre t h
      rw [before] at bad
      have val := congrArg Fin.val bad
      change (R t).state.val=8+1 at val
      have lim := (R t).state.isLt
      omega
    · let i := t-paid
      have time : paid+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at bad
      have contrary : (run exit x i).state=1 :=
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
      have small : i<s := by change t<paid+s at cap; dsimp [i]; omega
      have zero : (run exit x i).state=0 := proper i small
      rw [zero] at contrary
      exact (by decide : (0 : Fin 2)≠1) contrary
  · intro i cap
    rw [endpoint]
    exact letter i cap
  · intro z
    rw [endpoint]
    exact marker z
  · intro z
    rw [endpoint]
    exact body z
  · intro z changed
    rw [endpoint] at changed
    exact write z changed

end TwoTapes.Physical.Preparation
