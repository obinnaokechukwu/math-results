module
public import WindowTexActualRootPermanentMarkSeekMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual read-only leftward alignment to a physically
recorded guide, not the now-moving virtual head mark.
A starts to its right in the genuine bounded corridor. -/
theorem texActualRootClosingGuideSeekMaterial {a b : Nat}
    (mark : Fin a→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (N : Nat) (center : Int)
    (left : (-3:Int)*Int.ofNat N≤center) (before : center≤c.headA) (right : c.headA≤3*Int.ofNat N)
    (chart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → mark (c.tapeA z)=decide (z=center))
    (ownsA ownsB : Int→Prop) (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (park : ownsB c.headB) :
    let T:=signedRulerDriveTable (b:=b) mark .left .stay false
    let paid:=(c.headA-center).toNat+1
    let R:=run T c
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 1 ownsA ownsB ∧
    out.headA=center ∧ out.headB=c.headB ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB) ∧
    paid≤6*N+1 := by
  intro T paid R out
  let d:=(c.headA-center).toNat
  have cast : Int.ofNat d=c.headA-center:=Int.toNat_of_nonneg (by omega)
  have pos : 0<paid:=by dsimp only [paid]; omega
  have addr (i : Nat) : signedRulerAddress c.headA .left i=c.headA-Int.ofNat i:=by
    change c.headA+(-1)*Int.ofNat i=_
    rw [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
  have parked (i : Nat) : signedRulerAddress c.headB .stay i=c.headB:=by simp [signedRulerAddress,Motion.delta]
  have bounds (i : Nat) (hi : i<paid) : (-3:Int)*Int.ofNat N≤c.headA-Int.ofNat i ∧ c.headA-Int.ofNat i≤3*Int.ofNat N :=by
    have small : i≤d:=by dsimp only [paid,d] at *; omega
    have smallCast : Int.ofNat i≤Int.ofNat d:=Int.ofNat_le.mpr small
    have nonneg : 0≤Int.ofNat i:=Int.natCast_nonneg _
    rw [cast] at smallCast
    constructor <;> omega
  have observed (i : Nat) (hi : i<paid) : mark (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=paid) :=by
    rw [addr,chart _ (bounds i hi).1 (bounds i hi).2]
    apply decide_eq_decide.mpr
    constructor
    · intro e
      have v : Int.ofNat i=Int.ofNat d:=by rw [cast]; omega
      have eq:=Int.ofNat.inj v
      change i+1=d+1
      omega
    · intro eq
      change i+1=d+1 at eq
      have same : i=d:=by omega
      rw [same,cast]
      omega
  obtain ⟨active,done,visits⟩:=signedRulerDriveRun mark .left .stay false c paid pos entry observed ownsA ownsB
    (fun i hi=>by rw [addr]; exact grantA _ (bounds i hi).1 (bounds i hi).2)
    (fun i _=>by rw [parked]; exact park)
  change (∀ t<paid,R t=⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA .left t,
    signedRulerAddress c.headB .stay t⟩) at active
  change out=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (paid-1),
    signedRulerAddress c.headB .stay (paid-1)⟩ at done
  have distance : paid-1=d:=by rfl
  refine ⟨⟨?_,congrArg (fun x=>x.state) done,visits⟩,?_,?_,?_,?_⟩
  · intro t ht
    change (R t).state≠1
    rw [active t ht]
    change (0:Fin 2)≠1
    decide
  · rw [done]
    change signedRulerAddress c.headA .left (paid-1)=center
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
  · have diff : Int.ofNat d≤Int.ofNat (6*N) :=by
      rw [cast,show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]
      omega
    have cap : d≤6*N:=Int.ofNat_le.mp diff
    change d+1≤6*N+1
    omega

end TwoTapes.Physical.Preparation
