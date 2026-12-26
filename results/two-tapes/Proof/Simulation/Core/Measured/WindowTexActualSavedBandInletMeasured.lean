module
public import WindowTexActualFixedExpandedLocalPlacement
public import WindowTexActualExpandedSavedBandSeparation
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real parent-local saved-strip inlet, starting at the already
authored W high wall. One original advancing m-ruler pair
followed by a single actual B-right row reaches S=W+7m+1,
with the A slot at its same home. No address or measured length
is written into the finite control. -/
theorem texActualSavedBandInletMeasured {a b : Nat}
    (lo hi : Fin a→Bool) (c : Configuration 2 a b) (m : Nat)
    (W : Int) (mp : 0<m) (entry : c.state=0)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i)) :
    let first := signedRulerSweepPair (b:=b) lo hi .right .stay true false
    let one := signedRulerDriveTable (b:=b) (fun (_:Fin a)=>true) .stay .right true
    let T := phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    ReadOnlyBankRun T seed (m+m+1) 5 c.headA (W+Int.ofNat (7*m+1)) ownsA ownsB := by
  intro first one T seed
  have firstRun := texActualFixedForwardShortPair lo hi true c m mp entry guide ownsA ownsB leaseA
    (fun i h=>leaseB i (by simp at h; omega))
  let oneSeed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat m⟩
  have aOne (i : Nat) (_ : i<1) : ownsA (signedRulerAddress oneSeed.headA .stay i) := by
    simpa [oneSeed,signedRulerAddress,Motion.delta] using leaseA 0 mp
  have bOne (i : Nat) (h : i≤(if true then 1 else 1-1)) :
      ownsB (signedRulerAddress oneSeed.headB .right i) := by
    change ownsB (signedRulerAddress (c.headB+Int.ofNat m) .right i)
    simp only [signedRulerAddress,Motion.delta,Int.one_mul]
    change ownsB (c.headB+(m:Int)+(i:Int))
    rw [Int.add_assoc,←Int.natCast_add]
    exact leaseB _ (by simp at h; omega)
  obtain ⟨early,done,visits⟩ :=
    signedRulerDriveRun (fun (_:Fin a)=>true) .stay .right true oneSeed 1 (by decide) rfl
      (fun i hiI=> (decide_eq_true (by omega : i+1=1)).symm) ownsA ownsB aOne bOne
  have finalPose : c.headB+Int.ofNat m+1=W+Int.ofNat (7*m+1) := by
    rw [atWall]
    change W+((6*m:Nat):Int)+(m:Int)+1=W+((7*m+1:Nat):Int)
    omega
  have oneRun : ReadOnlyBankRun one oneSeed 1 1 c.headA (W+Int.ofNat (7*m+1)) ownsA ownsB := by
    refine ⟨?_,?_,visits⟩
    · intro t ht eq
      rw [early t ht] at eq
      exact (by decide : (0:Fin 2)≠1) eq
    · rw [←finalPose]
      simpa [oneSeed,signedRulerAddress,Motion.delta] using done
  exact readOnlyBankAppend first one (phaseSpliceOldCfg 2 c) (m+m) 1 3 0 1
    c.headA (c.headB+Int.ofNat m) c.headA (W+Int.ofNat (7*m+1))
    ownsA ownsB firstRun oneRun (by decide)

end TwoTapes.Physical.Preparation
