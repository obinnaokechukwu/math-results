module
public import WindowTexOriginalActualCorrectedDonorCopyAndRewind
public import WindowTexActualCorrectedDonorProtectedVisitsMaterial
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- From the actual later-direct stationary inlet, hold Aj and seek
the parent's original Bp. At that first real occurrence execute the
corrected shelf copy and return to Aj/Bp. Neither an assumed donor on
Aj nor any descendant B header is consulted. -/
theorem texActualLaterDirectDonorProtectedVisitsMaterial {p h b : Nat}
    (hp : 0<p) (hh : 0<h) (home live low high : Fin b → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) b) (entry : c.state=0)
    (Bp : Int) (s e : Nat) (pos : 0<e) (atD : c.headB=Bp+Int.ofNat s)
    (homeChart : ∀ z,Bp≤z → z≤c.headB → home (c.tapeB z)=decide (z=Bp))
    (corrected : ∀ i<e,let w := c.tapeB (Bp+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (ownsA ownsB grantA : Int → Prop) (park : ownsA c.headA)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (Bp+Int.ofNat i))
    (corridor : ∀ z,Bp≤z → z≤c.headB → ownsB z) :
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
    let _done := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3 : Fin 4))
    (∀ z,texActualDonorProtectedMaterial hp hh (out.tapeA z)=texActualDonorProtectedMaterial hp hh (c.tapeA z)) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro H donor seek copy back author T R paid out _done
  have below : Bp≤c.headB := by rw [atD]; have h : 0≤Int.ofNat s := Int.natCast_nonneg _; omega
  have homeRun : ReadOnlyBankRun seek c (s+1) 1 c.headA Bp ownsA ownsB := by
    have h := texOriginalWritebackActualParkedBHome home c entry Bp c.headB below (le_refl _)
      homeChart ownsA ownsB park corridor
    have len : (c.headB-Bp).toNat+1=s+1 := by
      have z : c.headB-Bp=Int.ofNat s := by omega
      rw [z,show (Int.ofNat s).toNat=s from Int.toNat_natCast s]
    rw [len] at h
    exact h
  let x : Configuration 2 (2*TexOriginalDirectDonorA p h) b := ⟨0,c.tapeA,c.tapeB,c.headA,Bp⟩
  obtain ⟨early,atStop,headA,headB,holdB,ink,newBit,body,exterior⟩ :=
    texOriginalActualCorrectedDonorCopyAndRewind hp hh live low high x e pos rfl corrected
      ownsA ownsB grantA leaseA leaseB
  let inlet := phaseSpliceOldMode 4 (0 : Fin 2)
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek author (1 : Fin 2) inlet c (s+1)
    (congrArg Configuration.state homeRun.2.1) homeRun.1
  have init : phaseSpliceView inlet (run seek c (s+1))=phaseSpliceOldCfg 4 x := by
    rw [homeRun.2.1]
    rfl
  have suffix (i : Nat) (p : 0<i) : R ((s+1)+i)=phaseSpliceNewCfg 2 (run author (phaseSpliceOldCfg 4 x) i) := by
    have q := post (i-1)
    rw [show i-1+1=i by omega,init] at q
    exact q
  have final : out=phaseSpliceNewCfg 2 (run author (phaseSpliceOldCfg 4 x) (e+(e+e))) :=
    suffix _ (by omega)
  obtain ⟨heldFields,authorVisits⟩:=texActualCorrectedDonorProtectedVisitsMaterial hp hh live low high x e pos rfl corrected
    ownsA ownsB grantA leaseA leaseB
  refine ⟨?_,?_⟩
  · intro z
    rw [final]
    exact heldFields z
  · intro t ht
    by_cases h:t≤s+1
    · have before : R t=phaseSpliceOldCfg 6 (run seek c t) := pre t h
      rw [before]
      exact homeRun.2.2 t h
    · let i:=t-(s+1)
      have ip : 0<i := by omega
      have icap : i≤e+(e+e) := by change t≤(s+1)+(e+(e+e)) at ht; omega
      have eq:=suffix i ip
      rw [show s+1+i=t by omega] at eq
      rw [eq]
      exact authorVisits i icap

end TwoTapes.Physical.Preparation
