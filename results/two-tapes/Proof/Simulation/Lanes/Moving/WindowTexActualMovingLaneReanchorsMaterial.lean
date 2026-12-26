module
public import WindowTexActualMovingIncomingClearWAndReturnMaterial
public import WindowTexOriginalActualActiveStageFindsNear
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After a selected signed W↔A lane transfer, A is at true
stage high (4m), B at that lane's actual signed W endpoint.
Rewind A to the independently painted current slot low; then
seek W-high in the bounded W-only corridor (no saved or sign cell
is scanned); both tapes echo. This is the real next-lane inlet. -/
theorem texActualMovingLaneReanchorsMaterial {a b : Nat}
    (slotLow : Fin a→Bool) (wHigh : Fin b→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (Aj W : Int) (m : Nat) (_mp : 0<m)
    (atCap : c.headA=Aj+Int.ofNat (4*m))
    (within : W≤c.headB ∧ c.headB≤W+Int.ofNat (6*m))
    (aChart : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ z,c.headB≤z→z≤W+Int.ofNat (6*m)→wHigh (c.tapeB z)=decide (z=W+Int.ofNat (6*m)))
    (ownsA ownsB : Int→Prop) (aLease : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→ ownsB z) :
    let rewind := signedRulerDriveTable (b:=b) slotLow .left .stay false
    let seek := texActualMovingWHighRightRows (a:=a) wHigh
    let T := phaseSpliceTable rewind seek (1:Fin 2) (0:Fin 2)
    let d := (W+Int.ofNat (6*m)-c.headB).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (4*m+1+d) (phaseSpliceNewMode 2 (1:Fin 2))
      Aj (W+Int.ofNat (6*m)) ownsA ownsB ∧ 4*m+1+d≤10*m+2 := by
  intro rewind seek T d
  have addr (i : Nat) (hi : i<4*m+1) : signedRulerAddress c.headA .left i=Aj+Int.ofNat (4*m-i) := by
    rw [atCap]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    change Aj+((4*m:Nat):Int)-(i:Int)=Aj+((4*m-i:Nat):Int)
    omega
  have seen (i : Nat) (hi : i<4*m+1) : slotLow (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=4*m+1) := by
    rw [addr i hi]
    exact (aChart _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by omega))
  have first := texOriginalActualStageASeek slotLow .left c entry (4*m+1) (by omega) seen ownsA ownsB
    (bLease c.headB within.1 within.2) (fun i hi=>by rw [addr i hi]; exact aLease _ (Nat.sub_le _ _))
  have aHome : signedRulerAddress c.headA .left (4*m+1-1)=Aj := by
    rw [addr _ (by omega),show 4*m-(4*m+1-1)=0 by omega]
    exact Int.add_zero _
  rw [aHome] at first
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,Aj,c.headB⟩
  let target := W+Int.ofNat (6*m)
  have cast : ((target-c.headB).toNat:Int)=target-c.headB := Int.toNat_of_nonneg (by exact sub_nonneg.mpr within.2)
  have coord (i : Nat) : signedRulerAddress x.headB .right i=c.headB+Int.ofNat i := by simp [x,signedRulerAddress,Motion.delta]
  have points (i : Nat) (hi : i<d) : c.headB≤signedRulerAddress x.headB .right i ∧ signedRulerAddress x.headB .right i≤target := by
    rw [coord]
    have cap : (i:Int)≤((target-c.headB).toNat:Int) := by
      change i<(target-c.headB).toNat+1 at hi
      omega
    rw [cast] at cap
    change c.headB≤c.headB+(i:Int) ∧ c.headB+(i:Int)≤target
    omega
  have marks (i : Nat) (hi : i<d) : wHigh (x.tapeB (signedRulerAddress x.headB .right i))=decide (i+1=d) := by
    change wHigh (c.tapeB (signedRulerAddress x.headB .right i))=_
    rw [bChart _ (points i hi).1 (points i hi).2]
    apply decide_eq_decide.mpr
    rw [coord]
    change c.headB+(i:Int)=target ↔ i+1=(target-c.headB).toNat+1
    omega
  have row (aa : Fin a) (bb : Fin b) : seek 0 aa bb=⟨if wHigh bb then 1 else 0,aa,bb,.stay,if wHigh bb then .stay else .right⟩ := rfl
  obtain ⟨early,hit,bHead,held⟩ := texMeasuredParkedBSeek seek (0:Fin 2) (1:Fin 2) wHigh .right row x d (Nat.succ_pos _) rfl marks
    ownsA ownsB (by simpa [x] using aLease 0 (Nat.zero_le _)) (fun i hi=>bLease _ (by have h:=(points i hi).1; omega) (points i hi).2)
  have bHome : (run seek x d).headB=target := by
    have dLast : d-1=(target-c.headB).toNat := by dsimp [d,target]
    rw [bHead,coord,dLast]
    change c.headB+((target-c.headB).toNat:Int)=target
    rw [cast]
    omega
  have second : ReadOnlyBankRun seek x d 1 Aj target ownsA ownsB := by
    refine ⟨fun t ht=>by rw [early t ht]; decide,?_,?_⟩
    · let z := run seek x d
      have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
      change z=_
      rw [eta,hit,(held d le_rfl).2.1,(held d le_rfl).2.2.1,(held d le_rfl).1,bHome]
    · intro t ht; exact ⟨(held t ht).2.2.2.1,(held t ht).2.2.2.2⟩
  refine ⟨readOnlyBankAppend rewind seek c (4*m+1) d (1:Fin 2) (0:Fin 2) (1:Fin 2) Aj c.headB Aj target
    ownsA ownsB first second (Nat.succ_pos _),?_⟩
  change 4*m+1+(target-c.headB).toNat+1≤10*m+2
  have h := within.1
  have h2 : target=W+((6*m:Nat):Int) := rfl
  omega

end TwoTapes.Physical.Preparation
