module
public import WindowTexOriginalActualAllMovingSaverTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed all-lane actual saved strip bank. Each selected
writer consumes the true assigned prefix in the current
active A slot, and returns both heads before the next.
The common marker once authored is retained. -/
theorem texOriginalActualAllMovingSaverMeasured {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (lo hi : Fin (TexActualSuccessShiftA p a)→Bool) (filler : Fin g)
    (base : Configuration 14 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : base.state=0) (Aj W : Int) (m : Nat) (used : Fin k→Nat) (mp : 0<m) (fit : ∀ j,used j≤m)
    (atA : base.headA=Aj) (atWall : base.headB=W+Int.ofNat (6*m))
    (chart : ∀ j : Fin k,∀ i<m,let x:=base.tapeA (Aj+Int.ofNat i); lo x=decide (i=0)∧hi x=decide (i+1=m)∧
      (texEpochIncomingSlotDatum hp E x j).2=decide (i<used j))
    (wallChart : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i))
    (leaseB : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (save : ∀ i<m,writesB (W+Int.ofNat (7*m+1)+Int.ofNat i)) :
    let T:=texOriginalActualAllMovingSaverTable hk hp hd hh hr hg D E lo hi filler
    let cost:=fun _ : Fin k=>(3*m+2)+m+(2*m+1)
    let paid:=texActualLaneClockMaterial cost k
    let R:=run T (texActualFixedLanePrefixSeedMaterial base (k-1))
    let y:=R paid
    let S:=W+Int.ofNat (7*m+1)
    let field:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<paid,(R t).state≠texOriginalActualAllMovingSaverStop k) ∧ y.state=texOriginalActualAllMovingSaverStop k ∧
    y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=base.tapeA ∧ texEpochRecordLeftRead hg (y.tapeB S)=true ∧
    (∀ j i,i<m→field (y.tapeB (S+Int.ofNat i)) j=
      (if i<used j then (texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) j).1 else filler,decide (i<used j))) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (base.tapeB z) j) ∧
    (∀ z,z≠S→texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠S+Int.ofNat i)→y.tapeB z=base.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z))) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid=k*(6*m+3) := by
  intro T cost paid R y S field
  let banks:=fun j : Fin k=>texOriginalActualMovingSaverLaneTable hp hd hh hr hg D E j lo hi filler
  let start:=texActualLaneStartMaterial banks (0:Fin 14) cost base
  let I:=fun (n : Nat) (x : Configuration 14 _ _)=>x.state=0 ∧ x.headA=Aj ∧ x.headB=W+Int.ofNat (6*m) ∧ x.tapeA=base.tapeA ∧
    (0<n→texEpochRecordLeftRead hg (x.tapeB S)=true) ∧
    (∀ j : Fin k,j.val<n→∀ i<m,field (x.tapeB (S+Int.ofNat i)) j=
      (if i<used j then (texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) j).1 else filler,decide (i<used j))) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (x.tapeB z) j=texEpochLaneGuideRead D hg (base.tapeB z) j) ∧
    (∀ z,z≠S→texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠S+Int.ofNat i)→x.tapeB z=base.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)))
  have step (j : Fin k) (x : Configuration 14 _ _) (held : I j.val x):
      let out:=run (banks j) x (cost j)
      TexOriginalMeasuredWriteBank (banks j) x (cost j) out ownsA ownsB ∧ out.state=13 ∧ I (j.val+1) (phaseSpliceView (0:Fin 14) out) := by
    intro out
    obtain ⟨mode,a,b,tape,left,done,guide,leftOther,off,raw⟩:=held
    let c:=phaseSpliceView (0:Fin 2) x
    have real(i : Nat)(hiI:i<m):let w:=c.tapeA (c.headA+Int.ofNat i); lo w=decide (i=0)∧hi w=decide (i+1=m)∧
        (texEpochIncomingSlotDatum hp E w j).2=decide (i<used j):=by
      dsimp only; rw [show c.tapeA=base.tapeA from tape,show c.headA=Aj from a]; exact chart j i hiI
    obtain ⟨measured,hit,aa,bb,ta,mark,ink,other,newGuide,newLeft,newOff,newRaw⟩:=
      texOriginalActualMovingSaverLane hp hd hh hr hg D E j lo hi filler c rfl W m (used j) mp (fit j) b real
      (fun z l h=>(guide z _).trans (wallChart z l h)) ownsA ownsB writesB
      (fun i hi=>by rw [show c.headA=Aj from a]; exact leaseA i hi) leaseB save
    have seed:phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))))=x:=by
      cases x with
      | mk state ta tb pa pb =>
        change state=0 at mode
        subst state
        rfl
    rw [seed] at measured hit aa bb ta mark ink other newGuide newLeft newOff newRaw
    refine ⟨measured,hit,⟨rfl,aa.trans a,bb.trans b,ta.trans tape,fun _=>mark,?_,?_,?_,?_,?_⟩⟩
    · intro l lt i hiI
      by_cases same:l=j
      · subst l; exact (ink i hiI).trans (by rw [show c.headA=Aj from a,show c.tapeA=base.tapeA from tape])
      · exact (other l same _).trans (done l (by have ne:l.val≠j.val:=fun h=>same (Fin.ext h); omega) i hiI)
    · intro z l; exact (newGuide z l).trans (guide z l)
    · intro z ne; exact (newLeft z ne).trans (leftOther z ne)
    · intro z away; exact (newOff z away).trans (off z away)
    · intro z; exact (newRaw z).trans (raw z)
  have initial:I 0 base:=⟨entry,atA,atWall,rfl,fun h=>False.elim (Nat.not_lt_zero _ h),
    fun j h=>False.elim (Nat.not_lt_zero _ h),fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl⟩
  have causal:∀ n≤k,I n (start n):=by
    intro n
    induction n with
    | zero=>intro _; exact initial
    | succ n ih =>
      intro hn
      have lt:n<k:=by omega
      have next:=(step ⟨n,lt⟩ (start n) (ih (by omega))).2.2
      change I (n+1) (texActualLaneStartMaterial banks 0 cost base (n+1))
      rw [texActualLaneStartMaterial,dite_eq_left lt]
      exact next
  have each:=fun j : Fin k=>step j (start j.val) (causal j.val j.isLt.le)
  have measured : ∀ j : Fin k,
      let x:=start j.val
      let v:=run (banks j) x (cost j)
      (v.state=13∨v.state=13) ∧
      (∀ t<cost j,(run (banks j) x t).state≠13∧(run (banks j) x t).state≠13) ∧
      (∀ t≤cost j,ownsA (run (banks j) x t).headA∧ownsB (run (banks j) x t).headB):=by
    intro j x v
    obtain ⟨h,hit,_⟩:=each j
    exact ⟨Or.inl hit,fun t ht=>by have n:=h.first t ht; rw [hit] at n; exact ⟨n,n⟩,h.visits⟩
  have pos:∀ j,0<cost j:=by intro j; dsimp [cost]; omega
  have nEq:k-1+1=k:=by omega
  have h:k-1<k:=by omega
  obtain ⟨pose,hit,early,visits⟩:=texActualFixedLanePrefixMeasuredMaterial banks (13:Fin 14) 13 0 cost pos base ownsA ownsB measured (k-1) h
  let last : Fin k:=⟨k-1,h⟩
  let out:=run (banks last) (start last.val) (cost last)
  have yPose:y=phaseSpliceNewCfg (14*(k-1)) out:=by
    change run T (texActualFixedLanePrefixSeedMaterial base (k-1)) (texActualLaneClockMaterial cost k)=_
    have time : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
      congrArg (texActualLaneClockMaterial cost) nEq.symm
    rw [time]
    exact pose
  have endChart:I k (phaseSpliceView (0:Fin 14) y):=by
    have final : I (k-1+1) (phaseSpliceView (0:Fin 14) out) := (each last).2.2
    rw [nEq] at final
    rw [yPose]
    exact final
  obtain ⟨_,aa,bb,tape,left,all,guide,leftOther,off,raw⟩:=endChart
  have term : y.state=texOriginalActualAllMovingSaverStop k := by
    change (run T (texActualFixedLanePrefixSeedMaterial base (k-1)) (texActualLaneClockMaterial cost k)).state=_
    have time : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
      congrArg (texActualLaneClockMaterial cost) nEq.symm
    rw [time]
    exact hit.elim (fun h=>h) (fun h=>h)
  refine ⟨fun t ht=>(early t (by rw [nEq]; exact ht)).1,term,aa,bb,tape,left hk,fun j i hi=>all j j.isLt i hi,
    guide,leftOther,off,raw,fun t ht=>visits t (by rw [nEq]; exact ht),?_⟩
  have bill:∀ n≤k,texActualLaneClockMaterial cost n=n*(6*m+3):=by
    intro n
    induction n with
    | zero=>intro _; simp [texActualLaneClockMaterial]
    | succ n ih =>
      intro h
      have lt : n<k := by omega
      have laneCost : cost ⟨n,lt⟩=6*m+3 := by dsimp [cost]; omega
      rw [texActualLaneClockMaterial,dite_eq_left lt,ih (by omega),laneCost]
      exact (Nat.succ_mul n (6*m+3)).symm
  exact bill k le_rfl

end TwoTapes.Physical.Preparation
