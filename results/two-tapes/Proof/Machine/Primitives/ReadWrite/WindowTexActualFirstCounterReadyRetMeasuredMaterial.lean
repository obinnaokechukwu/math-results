module
public import WindowTexActualFirstCounterReadyRetToLowMaterial
public import WindowTexActualFirstCounterReadyRetAfterLowMaterial
public import WindowTexActualCounterOneFromLowWriteMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualCounterReadyAppendRun {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (cut paid : Nat) :
    run T c (cut+paid)=run T (run T c cut) paid :=by
  induction paid with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

/-- The complete corrected first-only reverse bank on the genuine
high-to-low ruler, then genuine retained cue. Same original paid
clock and terminal, one actual digit write at ALo and original
cue erase at H. No new tape/head/clock witness is presumed. -/
theorem texActualFirstCounterReadyRetMeasuredMaterial {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 4 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ALo H : Int) (u : Nat) (up : 0<u) (apart : H<ALo)
    (high : c.headB=ALo+Int.ofNat (u-1))
    (chart : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (zero : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=0)
    (cue : ∀ z,H≤z → z≤c.headB →
      texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=H))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,H≤z → z≤c.headB → ownsB z)
    (grantLow : writesB ALo) (grantCue : writesB H) :
    let T:=texActualFirstCounterReadyRetTableMaterial F D hg lane
    let paid:=(c.headB-H).toNat+1+1
    let y:=run T c paid
    let changed:=overwrite c.tapeB ALo (F.put (c.tapeB ALo) true)
    TexOriginalMeasuredWriteBank T c paid y ownsA ownsB ∧ y.state=3 ∧
    y.headA=c.headA ∧ y.headB=H ∧ y.tapeA=c.tapeA ∧
    y.tapeB=overwrite changed H (texEpochLaneGuidePut D hg (changed H) lane.castSucc false) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=1 ∧ writesB ALo ∧ writesB H :=by
  intro T paid y changed
  let d:=(ALo-H).toNat
  have dCast:Int.ofNat d=ALo-H:=Int.toNat_of_nonneg (by omega)
  have dp:0<d:=by
    have z:Int.ofNat d>0:=by rw [dCast]; omega
    exact Int.ofNat_lt.mp z
  have dPose:ALo-1=H+Int.ofNat (d-1):=by
    have h:Int.ofNat (d-1)=Int.ofNat d-1:=Int.ofNat_sub (by omega)
    rw [h,dCast]
    omega
  obtain ⟨first,lowHit⟩:=texActualFirstCounterReadyRetToLowMaterial F D hg lane c entry ALo u up high (fun i hi=>(chart i hi).1)
  let x:=run T c u
  have xEq:x=⟨2,c.tapeA,changed,c.headA,ALo-1⟩:=lowHit
  have xMode:x.state=2:=congrArg Configuration.state xEq
  have xPose:x.headB=H+Int.ofNat (d-1):=(congrArg Configuration.headB xEq).trans dPose
  have xB : x.headB=ALo-1:=congrArg Configuration.headB xEq
  have ALoLe : ALo≤c.headB:=by rw [high]; exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have Hle : H≤c.headB:=apart.le.trans ALoLe
  have xCue : ∀ z,H≤z → z≤x.headB →
      texEpochLaneGuideRead D hg (x.tapeB z) lane.castSucc=decide (z=H):=by
    intro z lo hi
    rw [xB] at hi
    rw [xEq]
    have away:z≠ALo:=by omega
    change texEpochLaneGuideRead D hg (changed z) lane.castSucc=_
    have hold:changed z=c.tapeB z:=by simp [changed,overwrite,away]
    rw [hold]
    exact cue z lo ((show z≤ALo by omega).trans ALoLe)
  obtain ⟨later,atCue,finish⟩:=texActualFirstCounterReadyRetAfterLowMaterial F D hg lane x xMode H d dp xPose xCue
  have hCast:Int.ofNat ((c.headB-H).toNat)=c.headB-H:=Int.toNat_of_nonneg (sub_nonneg.mpr Hle)
  have paidEq:paid=u+(d+1):=by
    dsimp [paid]
    have base : (c.headB-H).toNat=d+(u-1):=by
      apply Int.ofNat_inj.mp
      change Int.ofNat ((c.headB-H).toNat)=Int.ofNat (d+(u-1))
      rw [hCast,show Int.ofNat (d+(u-1))=Int.ofNat d+Int.ofNat (u-1) from (Int.ofNat_add_ofNat _ _).symm,dCast,high]
      omega
    rw [base]
    omega
  have endEq:y=⟨3,c.tapeA,overwrite changed H (texEpochLaneGuidePut D hg (changed H) lane.castSucc false),c.headA,H⟩:=by
    change run T c paid=_
    rw [paidEq,texActualCounterReadyAppendRun T c u (d+1)]
    change run T x (d+1)=_
    rw [finish,xEq]
  have earlier : ∀ t<paid,(run T c t).state≠(3:Fin 4):=by
    intro t ht
    by_cases prev:t<u
    · rw [first t prev]
      change (0:Fin 4)≠3
      decide
    · let j:=t-u
      have tEq:t=u+j:=by dsimp [j]; omega
      have jle:j≤d:=by rw [paidEq,tEq] at ht; omega
      rw [tEq,texActualCounterReadyAppendRun T c u j]
      change (run T x j).state≠_
      rcases lt_or_eq_of_le jle with small|same
      · rw [later j small]
        change (2:Fin 4)≠3
        decide
      · rw [same,atCue]
        change (1:Fin 4)≠3
        decide
  have visits : ∀ t≤paid,ownsA (run T c t).headA∧ownsB (run T c t).headB:=by
    intro t ht
    by_cases prev:t<u
    · rw [first t prev]
      refine ⟨park,lease _ ?_ ?_⟩
      · change H≤ALo+Int.ofNat (u-1-t)
        exact apart.le.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      · rw [high]
        exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.sub_le _ _)) _
    · let j:=t-u
      have tEq:t=u+j:=by dsimp [j]; omega
      rw [tEq,texActualCounterReadyAppendRun T c u j]
      change ownsA (run T x j).headA∧ownsB (run T x j).headB
      have jle:j≤d+1:=by rw [paidEq,tEq] at ht; omega
      by_cases small:j<d
      · rw [later j small,xEq]
        refine ⟨park,lease _ (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) ?_⟩
        have bound: Int.ofNat (d-1-j)≤Int.ofNat (d-1):=Int.ofNat_le.mpr (Nat.sub_le _ _)
        have hi : H+Int.ofNat (d-1)≤c.headB:=by rw [←dPose]; exact (show ALo-1≤ALo by omega).trans ALoLe
        exact (Int.add_le_add_left bound _).trans hi
      · rcases (show j=d∨j=d+1 by omega) with eq|eq
        · rw [eq,atCue,xEq]
          exact ⟨park,lease H le_rfl Hle⟩
        · rw [eq,finish,xEq]
          exact ⟨park,lease H le_rfl Hle⟩
  have tapeAt(i : Nat):y.tapeB (ALo+Int.ofNat i)=changed (ALo+Int.ofNat i):=by
    rw [endEq]
    have ne:ALo+Int.ofNat i≠H:=ne_of_gt (apart.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i))))
    change overwrite changed H (texEpochLaneGuidePut D hg (changed H) lane.castSucc false) (ALo+Int.ofNat i)=_
    unfold overwrite
    rw [ite_eq_right ne]
  have newHead : F.digit (y.tapeB (ALo+Int.ofNat 0))=true:=by
    rw [tapeAt,show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero]
    change F.digit (overwrite c.tapeB ALo (F.put (c.tapeB ALo) true) ALo)=true
    simp only [overwrite,ite_true,F.digitPut]
  have newTail(i : Nat)(_hi:i<u)(ip:0<i):F.digit (y.tapeB (ALo+Int.ofNat i))=
      F.digit (c.tapeB (ALo+Int.ofNat i)):=by
    rw [tapeAt]
    have ne:ALo+Int.ofNat i≠ALo:=ne_of_gt (lt_add_of_pos_right ALo (Int.ofNat_lt.mpr ip))
    change F.digit (overwrite c.tapeB ALo (F.put (c.tapeB ALo) true) (ALo+Int.ofNat i))=_
    unfold overwrite
    rw [ite_eq_right ne]
  have value:=texActualCounterOneFromLowWriteMaterial u up _ _ zero newHead newTail
  have yA:y.headA=c.headA:=by rw [endEq]
  have yTape:y.tapeA=c.tapeA:=by rw [endEq]
  refine ⟨⟨?_,rfl,visits⟩,congrArg Configuration.state endEq,yA,
    congrArg Configuration.headB endEq,yTape,congrArg Configuration.tapeB endEq,?_,value,grantLow,grantCue⟩
  · rw [congrArg Configuration.state endEq]
    exact earlier
  · intro i hi
    dsimp only
    rw [tapeAt]
    by_cases h:i=0
    · subst i
      rw [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero]
      change F.lo (overwrite c.tapeB ALo (F.put (c.tapeB ALo) true) ALo)=_ ∧
        F.hi (overwrite c.tapeB ALo (F.put (c.tapeB ALo) true) ALo)=_
      simp only [overwrite,ite_true,F.loPut,F.hiPut]
      simpa only [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero] using chart 0 hi
    · have ne:ALo+Int.ofNat i≠ALo:=ne_of_gt (lt_add_of_pos_right ALo (Int.ofNat_lt.mpr (Nat.pos_of_ne_zero h)))
      have held:changed (ALo+Int.ofNat i)=c.tapeB (ALo+Int.ofNat i):=by
        unfold changed overwrite
        rw [ite_eq_right ne]
      rw [held]
      exact chart i hi

end TwoTapes.Physical.Preparation
