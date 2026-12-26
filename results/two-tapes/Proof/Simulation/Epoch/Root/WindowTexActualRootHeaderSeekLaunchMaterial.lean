module
public import WindowTexActualRootUnaryHeaderGrowthRowsMaterial
public import WindowTexActualRootBDirectionalSweepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualRootHeaderApproachMaterial {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

/-- An actual paid move from the record origin to the last
header cell, followed by the real leftward first-header seek.
The approach prevents any unproved record-origin flag from
being consulted. A remains parked at its true scratch origin. -/
def texActualRootHeaderSeekLaunchTableMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β) : Table 4 a b :=
  let mark:=fun w=>C.token w && C.first w
  phaseSpliceTable texActualRootHeaderApproachMaterial
    (texActualRootSwapTableMaterial (signedRulerDriveTable (b:=a) mark .left .stay false)) 1 0

theorem texActualRootHeaderSeekLaunchMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 2 a b) (entry : c.state=0)
    (s : Nat) (positive : 0<s)
    (chart : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤s,ownsB (c.headB-Int.ofNat i)) :
    let T:=texActualRootHeaderSeekLaunchTableMaterial C
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=1+s
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 3 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB-Int.ofNat s ∧ out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB :=by
  intro T seed paid out
  let U:=texActualRootHeaderApproachMaterial (a:=a) (b:=b)
  let mark:=fun w=>C.token w && C.first w
  let V0:=signedRulerDriveTable (b:=a) mark .left .stay false
  let V:=texActualRootSwapTableMaterial V0
  let x:=run U c 1
  have row : U c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩:=by
    rw [entry]
    rfl
  have echoA : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA:=by
    funext z
    by_cases eq : z=c.headA <;> simp [overwrite,eq]
  have echoB : overwrite c.tapeB c.headB (c.tapeB c.headB)=c.tapeB:=by
    funext z
    by_cases eq : z=c.headB <;> simp [overwrite,eq]
  have done1 : x=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-1⟩:=by
    change step U c=_
    unfold step
    rw [row]
    dsimp only
    rw [echoA,echoB]
    simp [Motion.delta,Int.sub_eq_add_neg]
  have first : TexEpochMeasuredBankCut U c 1 1 ownsA ownsB:=by
    refine ⟨?_,congrArg (fun q=>q.state) done1,?_⟩
    · intro t ht
      have eq : t=0:=by omega
      subst t
      change c.state≠1
      rw [entry]
      decide
    · intro t ht
      have eq : t=0 ∨ t=1:=by omega
      rcases eq with rfl | rfl
      · change ownsA c.headA ∧ ownsB c.headB
        have h:=lease 0 (Nat.zero_le _)
        change ownsB (c.headB-0) at h
        exact ⟨park,by simpa only [Int.sub_zero] using h⟩
      · change ownsA x.headA ∧ ownsB x.headB
        rw [done1]
        exact ⟨park,lease 1 positive⟩
  let d:=phaseSpliceView (0:Fin 2) x
  let ds:=texActualRootSwapCfgMaterial d
  have dA : d.headA=c.headA:=congrArg (fun q=>q.headA) done1
  have dB : d.headB=c.headB-1:=congrArg (fun q=>q.headB) done1
  have dTapeA : d.tapeA=c.tapeA:=congrArg (fun q=>q.tapeA) done1
  have dTapeB : d.tapeB=c.tapeB:=congrArg (fun q=>q.tapeB) done1
  have addr (i : Nat) : signedRulerAddress ds.headA .left i=c.headB-Int.ofNat (i+1):=by
    change d.headB+(-1)*Int.ofNat i=_
    rw [dB,Int.neg_mul,Int.one_mul,show Int.ofNat (i+1)=Int.ofNat i+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
    omega
  have parked (i : Nat) : signedRulerAddress ds.headB .stay i=c.headA:=by
    change d.headA+0*Int.ofNat i=_
    rw [Int.zero_mul,Int.add_zero,dA]
  have observed (i : Nat) (hi : i<s) : mark (ds.tapeA (signedRulerAddress ds.headA .left i))=decide (i+1=s):=by
    rw [addr]
    change (C.token (d.tapeB (c.headB-Int.ofNat (i+1))) && C.first (d.tapeB (c.headB-Int.ofNat (i+1))))=_
    rw [dTapeB,(chart (i+1) (by omega) (by omega)).1]
    exact (chart (i+1) (by omega) (by omega)).2
  obtain ⟨active,done,visits⟩:=signedRulerDriveRun mark .left .stay false ds s positive rfl observed ownsB ownsA
    (fun i hi=>by rw [addr]; exact lease (i+1) (by omega))
    (fun i _=>by rw [parked]; exact park)
  have join (t : Nat) : texActualRootSwapCfgMaterial (run V d t)=run V0 ds t:=texActualRootSwapRunMaterial V0 d t
  have second : TexEpochMeasuredBankCut V d s 1 ownsA ownsB:=by
    refine ⟨?_,(congrArg (fun q=>q.state) ((join s).trans done)),?_⟩
    · intro t ht bad
      have h:=(join t).trans (active t ht)
      have e:=congrArg (fun q=>q.state) h
      change (run V d t).state=0 at e
      have no : (0:Fin 2)≠1:=by decide
      exact no (e.symm.trans bad)
    · intro t ht
      have h:=visits t ht
      have eqA:=congrArg (fun q=>q.headB) (join t)
      have eqB:=congrArg (fun q=>q.headA) (join t)
      exact ⟨by change ownsA (texActualRootSwapCfgMaterial (run V d t)).headB; rw [eqA]; exact h.2,
        by change ownsB (texActualRootSwapCfgMaterial (run V d t)).headA; rw [eqB]; exact h.1⟩
  have terminal:=(join s).trans done
  have yA : (run V d s).headA=c.headA:=(congrArg (fun q=>q.headB) terminal).trans (parked _)
  have yB : (run V d s).headB=c.headB-Int.ofNat s:=by
    have h:=congrArg (fun q=>q.headA) terminal
    change (run V d s).headB=signedRulerAddress ds.headA .left (s-1) at h
    rw [h,addr,show s-1+1=s from by omega]
  have yTapeA : (run V d s).tapeA=c.tapeA:=(congrArg (fun q=>q.tapeB) terminal).trans dTapeA
  have yTapeB : (run V d s).tapeB=c.tapeB:=(congrArg (fun q=>q.tapeA) terminal).trans dTapeB
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c 1 s 1 0 1 ownsA ownsB first second positive
  have final : out=phaseSpliceNewCfg 2 (run V d s):=last
  exact ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans yB,
    (congrArg (fun q=>q.tapeA) final).trans yTapeA,(congrArg (fun q=>q.tapeB) final).trans yTapeB⟩

end TwoTapes.Physical.Preparation
