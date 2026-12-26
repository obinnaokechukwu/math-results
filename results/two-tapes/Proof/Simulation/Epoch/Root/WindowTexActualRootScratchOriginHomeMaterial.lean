module
public import WindowTexActualRootOriginScratchPrepareMaterial
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual uniquely authored scratch origin tag drives the
paid leftward seek. The virtual head mark is not consulted.
Both tapes are preserved, and every paid visit is bounded. -/
theorem texActualRootScratchOriginHomeMaterial {a b : Nat}
    (c : Configuration 2 (2*a) b) (entry : c.state=0) (N : Nat)
    (rightOfOrigin : 0≤c.headA) (inside : c.headA≤3*Int.ofNat N)
    (chart : ∀ z,0≤z → z≤3*Int.ofNat N →
      stationarySlotPayload (by decide : 0<2) (c.tapeA z)=(if z=0 then (1:Fin 2) else 0))
    (ownsA ownsB : Int→Prop)
    (grantA : ∀ z,0≤z → z≤3*Int.ofNat N → ownsA z) (park : ownsB c.headB) :
    let mark:=fun w : Fin (2*a)=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
    let T:=signedRulerDriveTable (b:=b) mark .left .stay false
    let paid:=c.headA.toNat+1
    let R:=run T c
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 1 ownsA ownsB ∧ out.headA=0 ∧ out.headB=c.headB ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB) ∧ paid≤3*N+1 :=by
  intro mark T paid R out
  let d:=c.headA.toNat
  have cast : Int.ofNat d=c.headA:=Int.toNat_of_nonneg rightOfOrigin
  have pos : 0<paid:=Nat.succ_pos _
  have addr (i : Nat) : signedRulerAddress c.headA .left i=c.headA-Int.ofNat i :=by
    change c.headA+(-1)*Int.ofNat i=_
    rw [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
  have parked (i : Nat) : signedRulerAddress c.headB .stay i=c.headB:=by simp [signedRulerAddress,Motion.delta]
  have bounds (i : Nat) (hi : i<paid) : 0≤c.headA-Int.ofNat i ∧ c.headA-Int.ofNat i≤3*Int.ofNat N :=by
    have small : i≤d:=by dsimp only [paid,d] at *; omega
    have smallCast : Int.ofNat i≤Int.ofNat d:=Int.ofNat_le.mpr small
    have nonneg : 0≤Int.ofNat i:=Int.natCast_nonneg _
    rw [cast] at smallCast
    constructor <;> omega
  have observed (i : Nat) (hi : i<paid) : mark (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=paid) :=by
    rw [addr]
    change decide (stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA-Int.ofNat i))=(1:Fin 2))=_
    rw [chart _ (bounds i hi).1 (bounds i hi).2]
    have iffEq : (c.headA-Int.ofNat i=0)↔i+1=paid:=by
      constructor
      · intro e
        have v : Int.ofNat i=Int.ofNat d:=by rw [cast]; omega
        have eq:=Int.ofNat.inj v
        change i+1=d+1
        omega
      · intro e
        change i+1=d+1 at e
        have same : i=d:=by omega
        rw [same,cast]
        omega
    by_cases hit : c.headA-Int.ofNat i=0
    · rw [ite_eq_left hit]
      exact (show decide ((1:Fin 2)=1)=true from rfl).trans (decide_eq_true_eq.mpr (iffEq.mp hit)).symm
    · rw [ite_eq_right hit]
      exact (show decide ((0:Fin 2)=1)=false from rfl).trans (decide_eq_false_iff_not.mpr (fun h=>hit (iffEq.mpr h))).symm
  obtain ⟨active,done,visits⟩:=signedRulerDriveRun mark .left .stay false c paid pos entry observed ownsA ownsB
    (fun i hi=>by rw [addr]; exact grantA _ (bounds i hi).1 (bounds i hi).2)
    (fun i _=>by rw [parked]; exact park)
  change (∀ t<paid,R t=⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA .left t,signedRulerAddress c.headB .stay t⟩) at active
  change out=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (paid-1),signedRulerAddress c.headB .stay (paid-1)⟩ at done
  have distance : paid-1=d:=by rfl
  refine ⟨⟨?_,congrArg (fun x=>x.state) done,visits⟩,?_,?_,?_,?_⟩
  · intro t ht
    change (R t).state≠1
    rw [active t ht]
    change (0:Fin 2)≠1
    decide
  · rw [done]
    change signedRulerAddress c.headA .left (paid-1)=0
    rw [addr,distance,cast]
    omega
  · rw [done]
    exact parked _
  · intro t ht
    by_cases eq : t=paid
    · rw [eq]
      change out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB
      rw [done]
      exact ⟨rfl,rfl⟩
    · rw [active t (Nat.lt_of_le_of_ne ht eq)]
      exact ⟨rfl,rfl⟩
  · have diff : Int.ofNat d≤Int.ofNat (3*N):=by
      rw [cast,show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _]
      exact inside
    have cap : d≤3*N:=Int.ofNat_le.mp diff
    change d+1≤3*N+1
    omega

end TwoTapes.Physical.Preparation
