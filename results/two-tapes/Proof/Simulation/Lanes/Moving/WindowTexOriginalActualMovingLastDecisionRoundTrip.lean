module
public import WindowTexOriginalActualCounterReturnBoth
public import WindowTexCounterActualArbitrarySlotDecision
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Last decision around the actual local arithmetic, including
the paid return to the same W-high. A fresh selected guide at the
current W-high is authored before the trip; the reverse seek
reads that unique cue, not a nonlogical sign bit or saved-left.
The cue is erased after use, restoring every physical byte.
Counter is never incremented by this classifier. -/
theorem texOriginalActualMovingLastDecisionRoundTrip {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw) (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (guide : Fin (TexEpochRecordGuideSize r*b) → Bool)
    (guideFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → guide x=guide y)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Aj W Bc arithmeticLow : Int) (m n u j : Nat) (mp : 0<m) (np : 10≤n) (up : 0<u) (uCap : u≤2*m)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m))
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (zero : ∀ z,c.headB≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (ownsA ownsB writesB : Int → Prop) (park : ownsA Aj)
    (corridor : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i)) (grant : writesB c.headB) :
    let cue:=texOriginalActualShiftRetainedCueRows (a:=a) D hg lane true
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=TexEpochRecordGuideSize r*b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
    let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
    let read:=texOriginalActualLastCounterReadRows (a:=a) F
    let decideBank:=phaseSpliceTable route read (5:Fin 6) (0:Fin 4)
    let first:=phaseSpliceTable cue decideBank (1:Fin 2) (0:Fin 10)
    let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let ret:=phaseSpliceTable (taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark)
      (texOriginalActualShiftRetainedCueRows (a:=a) D hg lane false) (1:Fin 2) (0:Fin 2)
    let T:=texOriginalActualFitStickySplice first (texOriginalActualCounterReturnBoth ret)
      (10:Fin 12) (11:Fin 12) (0:Fin 8) (4:Fin 8)
    let seed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)+u
    let e:=((Bc-2)-c.headB).toNat+1+1
    let paid:=1+d+e
    let R:=run T seed
    let y:=R paid
    (∀ t<paid,(R t).state≠(15:Fin 20)∧(R t).state≠(19:Fin 20)) ∧
    y.state=(if j+1=2^u then (19:Fin 20) else 15) ∧
    y.headA=Aj ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ j<2^u ∧ paid≤(2*n+3)*m := by
  intro cue near goLow route read decideBank first mark ret T seed d e paid R y
  have wide : Int.ofNat (12*m)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr (Nat.mul_le_mul_right m (by omega))
  have wideCast : Int.ofNat (12*m)=Int.ofNat (6*m)+Int.ofNat (6*m) := by
    rw [show 12*m=6*m+6*m by omega]
    exact (Int.ofNat_add_ofNat _ _).symm
  rw [wideCast] at wide
  have small : Int.ofNat (u-1)≤Int.ofNat (2*m) := Int.ofNat_le.mpr (by omega)
  have reserve : Int.ofNat (2*m+3)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (by omega)
  have reserveCast : Int.ofNat (2*m+3)=Int.ofNat (2*m)+3 := (Int.ofNat_add_ofNat _ 3).symm
  rw [reserveCast] at reserve
  have wallBound:c.headB≤Bc-2:=by
    have nonneg : 0≤Int.ofNat (2*m) := Int.ofNat_le.mpr (Nat.zero_le _)
    rw [atB,layout]
    omega
  have atArith:c.headB<arithmeticLow:=by
    have h := high
    rw [layout] at h
    rw [atB]
    omega
  have parkA:ownsA c.headA:=atA.symm ▸ park
  obtain ⟨cMode,cA,cB,cTape,cHere,cOff,cOther,cLeft,cRaw,cVisit,_⟩:=
    texOriginalActualShiftRetainedCuePaid D hg lane true c entry ownsA ownsB writesB parkA (corridor _ le_rfl (by omega)) grant
  let stamped:=run cue c 1
  let x:=phaseSpliceView (0:Fin 2) stamped
  have xA:x.headA=Aj:=cA.trans atA
  have xB:x.headB=c.headB:=cB
  have xIndex : texSlotCounterValue u (fun i=>F.digit (x.tapeB (arithmeticLow+Int.ofNat i)))=j:=by
    rw [←index]; apply texSlotCounterValueCongr
    intro i hi
    have nn : 0≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    rw [show x.tapeB (arithmeticLow+Int.ofNat i)=c.tapeB (arithmeticLow+Int.ofNat i) from cOff _ (by omega)]
  have xRuler (i : Nat)(hi:i<u):let w:=x.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=by
    dsimp only
    have nn : 0≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    rw [show x.tapeB (arithmeticLow+Int.ofNat i)=c.tapeB (arithmeticLow+Int.ofNat i) from cOff _ (by omega)]
    exact ruler i hi
  obtain ⟨dEarly,dMode,dA,dB,dTapeA,dTapeB,dVisit,dBound,dCap⟩:=
    texOriginalActualMovingLastDecisionFromWall F guide x rfl Aj W Bc arithmeticLow m n u j mp np up uCap
      xA (xB.trans atB) layout high
      (fun z lo hi=>(guideFactor _ _ (cRaw z)).trans (rightChart z (by rw [←xB]; exact lo) hi))
      xRuler xIndex ownsA ownsB park (by rw [xB]; exact corridor) arith
  rw [xB] at dEarly dMode dA dB dTapeA dTapeB dVisit dCap
  let dSeed:=phaseSpliceView (0:Fin 10) stamped
  let dst:=run decideBank dSeed d
  have stampMode : stamped.state=1 := cMode
  have cMeasured:TexOriginalMeasuredWriteBank cue c 1 stamped ownsA ownsB:=by
    refine ⟨?_,rfl,cVisit⟩
    intro t ht
    have eq : t=0 := Nat.lt_one_iff.mp ht
    subst t
    change c.state≠stamped.state
    rw [entry,stampMode]
    decide
  have dMeasured:TexOriginalMeasuredWriteBank decideBank dSeed d dst ownsA ownsB:=by
    refine ⟨?_,rfl,dVisit⟩
    rw [show dst.state=(if j+1=2^u then (9:Fin 10) else 8) from dMode]
    intro t ht
    by_cases h:j+1=2^u
    · rw [ite_eq_left h]; exact (dEarly t ht).2
    · rw [ite_eq_right h]; exact (dEarly t ht).1
  have joined:=texOriginalMeasuredWriteBankAppend cue decideBank c stamped (0:Fin 10) dst 1 d (by dsimp [d]; omega)
    ownsA ownsB cMeasured dMeasured
  rw [cMode] at joined
  let firstOut:=phaseSpliceNewCfg 2 dst
  have actualFirst:run first (phaseSpliceOldCfg 10 c) (1+d)=firstOut:=joined.atStop
  have cueFirst (t:Nat) (hi:t<1) : (run cue c t).state≠1 := by
    have eq:t=0 := Nat.lt_one_iff.mp hi
    subst t
    change c.state≠1
    rw [entry]
    decide
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst cue decideBank (1:Fin 2) (0:Fin 10) c 1 cMode cueFirst
  have preExact (t:Nat)(hi:t≤1) : run first (phaseSpliceOldCfg 10 c) t=phaseSpliceOldCfg 10 (run cue c t) := pre t hi
  have postExact (t:Nat) : run first (phaseSpliceOldCfg 10 c) (1+(t+1))=phaseSpliceNewCfg 2 (run decideBank dSeed (t+1)) := post t
  have bothEarly:∀ t<1+d,(run first (phaseSpliceOldCfg 10 c) t).state≠(10:Fin 12)∧(run first (phaseSpliceOldCfg 10 c) t).state≠(11:Fin 12):=by
    intro t ht
    by_cases before:t≤1
    · rw [preExact t before]
      constructor <;> intro eq <;> have v:=congrArg Fin.val eq <;> have b:=(run cue c t).state.isLt <;> dsimp [phaseSpliceOldCfg,phaseSpliceOldMode] at v <;> omega
    · have time:t=1+(t-1-1+1):=by omega
      have earlyTime : t-1-1+1<d := by omega
      rw [time,postExact (t-1-1)]
      constructor
      · intro eq; apply (dEarly _ earlyTime).1; apply Fin.ext
        have v:=congrArg Fin.val eq
        change 2+(run decideBank dSeed (t-1-1+1)).state.val=2+8 at v
        exact Nat.add_left_cancel v
      · intro eq; apply (dEarly _ earlyTime).2; apply Fin.ext
        have v:=congrArg Fin.val eq
        change 2+(run decideBank dSeed (t-1-1+1)).state.val=2+9 at v
        exact Nat.add_left_cancel v
  let last:=decide (j+1=2^u)
  have firstMode:firstOut.state=(if last then (11:Fin 12) else 10):=by
    change phaseSpliceNewMode 2 dst.state=_
    rw [show dst.state=(if j+1=2^u then (9:Fin 10) else 8) from dMode]
    by_cases h:j+1=2^u
    · have yes : last=true := decide_eq_true_eq.mpr h
      rw [ite_eq_left h,yes]
      rfl
    · have no : last=false := decide_eq_false h
      rw [ite_eq_right h,no]
      rfl
  have hit:(run first (phaseSpliceOldCfg 10 c) (1+d)).state=10∨(run first (phaseSpliceOldCfg 10 c) (1+d)).state=11:=by
    rw [actualFirst,firstMode]; cases last <;> simp
  let z:=phaseSpliceView (0:Fin 2) firstOut
  have zA:z.headA=Aj:=dA
  have zB:z.headB=Bc-2:=dB
  have zRaw:z.tapeB=stamped.tapeB:=dTapeB
  have chart : ∀ v,c.headB≤v → v≤Bc-2 → mark (z.tapeB v)=decide (v=c.headB):=by
    intro v lo hi
    rw [zRaw]
    exact texOriginalActualShiftRetainedCueUnique D hg lane c entry (Bc-2) wallBound zero ownsA ownsB writesB parkA (corridor _ le_rfl (by omega)) grant v lo hi
  have relative:Bc=c.headB+Int.ofNat ((n-6+2)*m):=by
    have nat : 6*m+(n-6+2)*m=(n+2)*m := by rw [←Nat.add_mul,show 6+(n-6+2)=n+2 by omega]
    have cast : Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m)=Int.ofNat ((n+2)*m) := by
      rw [show Int.ofNat (6*m)+Int.ofNat ((n-6+2)*m)=Int.ofNat (6*m+(n-6+2)*m) from Int.ofNat_add_ofNat _ _,nat]
    rw [atB,layout,Int.add_assoc,cast]
  obtain ⟨rEarly,rMode,rA,rB,rTape,cleared,rOff,rOther,rLeft,rRaw,rVisit,rCap⟩:=
    texOriginalActualShiftReturnsToRetainedCue D hg lane z rfl c.headB Bc (n-6) m 0 mp (Nat.zero_le _) (by omega) relative zB
      (by simp only [show Int.ofNat 0=0 from rfl,Int.add_zero,zB]; exact chart)
      ownsA ownsB writesB (zA.symm ▸ park) (by simp only [show Int.ofNat 0=0 from rfl,Int.add_zero,zB]; intro v lo hi; exact corridor v lo (by omega))
      (by simpa using grant)
  rw [zB,show Int.ofNat 0=0 from rfl,Int.add_zero] at rEarly rMode rA rB rTape cleared rOff rOther rLeft rRaw rVisit rCap
  let rs:=phaseSpliceOldCfg 2 z
  let rOut:=run ret rs e
  let embed := fun v : Configuration 4 a (TexEpochRecordGuideSize r*b) =>
    (⟨texOriginalActualCounterReturnMode last v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration 8 a (TexEpochRecordGuideSize r*b))
  have newSeed:phaseSpliceView (if firstOut.state=10 then (0:Fin 8) else 4) firstOut=embed rs:=by
    rw [firstMode]
    change (⟨if (if last then (11:Fin 12) else 10)=10 then (0:Fin 8) else 4, firstOut.tapeA,firstOut.tapeB,firstOut.headA,firstOut.headB⟩ : Configuration 8 a (TexEpochRecordGuideSize r*b))=
      ⟨texOriginalActualCounterReturnMode last (0:Fin 4),firstOut.tapeA,firstOut.tapeB,firstOut.headA,firstOut.headB⟩
    cases h:last <;> rfl
  have replay:=texOriginalActualCounterReturnBothReplay ret last rs e
  have splice:=texOriginalActualFitStickySpliceAtFirst first (texOriginalActualCounterReturnBoth ret) (10:Fin 12) (11:Fin 12)
    (0:Fin 8) (4:Fin 8) (phaseSpliceOldCfg 10 c) (1+d) hit bothEarly
  have replayExact (i:Nat)(hi:i≤e) :
      run (texOriginalActualCounterReturnBoth ret) (embed rs) i=embed (run ret rs i) := replay i hi
  have preR (t:Nat)(hi:t≤1+d) : R t=phaseSpliceOldCfg 8 (run first (phaseSpliceOldCfg 10 c) t) := splice.1 t hi
  have postR (i:Nat)(hi:i+1≤e) :
      R (1+d+(i+1))=phaseSpliceNewCfg 12 (embed (run ret rs (i+1))) := by
    have h:=splice.2 i
    rw [actualFirst,newSeed,replayExact (i+1) hi] at h
    exact h
  have exactEnd:y=phaseSpliceNewCfg 12 (embed rOut):=by
    have pos : 0<e := by dsimp [e]; omega
    have eq : e-1+1=e := by omega
    have h := postR (e-1) (by omega)
    rw [eq] at h
    exact h
  have mode:y.state=(if j+1=2^u then (19:Fin 20) else 15):=by
    rw [exactEnd]
    change phaseSpliceNewMode 12 (texOriginalActualCounterReturnMode last rOut.state)=_
    rw [show rOut.state=3 from rMode]
    by_cases h:j+1=2^u
    · have yes : last=true := decide_eq_true_eq.mpr h
      rw [ite_eq_left h,yes]
      rfl
    · have no : last=false := decide_eq_false h
      rw [ite_eq_right h,no]
      rfl
  refine ⟨?_,mode,?_,?_,?_,?_,?_,dBound,?_⟩
  · intro t ht
    by_cases before:t≤1+d
    · rw [preR t before]
      constructor <;> intro eq <;> have v:=congrArg Fin.val eq <;> have b:=(run first (phaseSpliceOldCfg 10 c) t).state.isLt <;> dsimp [phaseSpliceOldCfg,phaseSpliceOldMode] at v <;> omega
    · have time:t=1+d+(t-(1+d)-1+1):=by omega
      have il:t-(1+d)-1+1<e:=by dsimp [paid] at ht; omega
      rw [time,postR (t-(1+d)-1) il.le]
      let stateVal := (run ret rs (t-(1+d)-1+1)).state.val
      have ne : stateVal≠3 := fun h=>rEarly _ il (Fin.ext h)
      have bound : stateVal<4 := (run ret rs _).state.isLt
      constructor
      · intro eq
        have v:=congrArg Fin.val eq
        change 12+((if last then 4 else 0)+stateVal)=15 at v
        cases h:last
        · rw [h] at v
          change 12+(0+stateVal)=15 at v
          omega
        · rw [h] at v
          change 12+(4+stateVal)=15 at v
          omega
      · intro eq
        have v:=congrArg Fin.val eq
        change 12+((if last then 4 else 0)+stateVal)=19 at v
        cases h:last
        · rw [h] at v
          change 12+(0+stateVal)=19 at v
          omega
        · rw [h] at v
          change 12+(4+stateVal)=19 at v
          omega
  · rw [exactEnd]; exact rA.trans zA
  · rw [exactEnd]; exact rB
  · rw [exactEnd]
    change rOut.tapeA=c.tapeA
    exact rTape.trans (dTapeA.trans cTape)
  · rw [exactEnd]
    change rOut.tapeB=c.tapeB
    funext v
    by_cases same:v=c.headB
    · subst v
      apply texOriginalActualGuideWordExt D hg
      · exact (rLeft _).trans (by rw [zRaw]; exact cLeft _)
      · intro l
        by_cases chosen:l=lane.castSucc
        · subst l; exact (cleared _ le_rfl wallBound).trans (zero _ le_rfl wallBound).symm
        · exact (rOther _ _ chosen).trans (by rw [zRaw]; exact cOther _ _ chosen)
      · exact (rRaw _).trans (by rw [zRaw]; exact cRaw _)
    · exact (rOff v same).trans (by rw [zRaw]; exact cOff v same)
  · intro t ht
    by_cases before:t≤1+d
    · rw [preR t before]; exact joined.visits t before
    · have time:t=1+d+(t-(1+d)-1+1):=by omega
      have il:t-(1+d)-1+1≤e:=by dsimp [paid] at ht; omega
      rw [time,postR (t-(1+d)-1) il]
      exact rVisit _ il
  · dsimp [paid]
    have cap:(n-6+2)*m=(n-4)*m:=by congr 1; omega
    rw [cap] at rCap
    rw [show (2*n+3)*m=(n+4)*m+(n-4)*m+3*m by
      have e:n+4+(n-4)+3=2*n+3:=by omega
      rw [←Nat.add_mul,←Nat.add_mul,e]]
    omega

end TwoTapes.Physical.Preparation
