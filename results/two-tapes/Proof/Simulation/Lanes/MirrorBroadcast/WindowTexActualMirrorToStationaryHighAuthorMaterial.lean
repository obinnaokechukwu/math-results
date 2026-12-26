module
public import WindowTexActualEpochMirrorToStationaryLeft
public import WindowTexActualStationaryHighAuthorReverseSeekMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same literal first six modes as authentic mirror-to-D,
followed by the actual same-width stationary high author scan.
The first five old live rows are unchanged; old terminal mode5
produces the new final seek row in this distinct literal suffix. -/
def texActualMirrorToStationaryHighAuthorTableMaterial {a b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool) :
    Table 8 a (TexEpochRecordGuideSize r*b) :=
  let one:=texEpochActualBLeftOneTable (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let seek:=texEpochActualBLeftSeekTable (a:=a) (texEpochRecordLeftRead (b:=b) hg)
  let first:=phaseSpliceTable one seek (1:Fin 2) (0:Fin 2)
  let second:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
  phaseSpliceTable second
    (texActualStationaryHighAuthorReverseSeekTableMaterial (a:=a) (b:=b) G hg recordEnd)
    (5:Fin 6) (0:Fin 2)

/-- Literal unchanged old rows before the paid final stationary
seek. A distinct same-width suffix, not equality of whole P. -/
theorem texActualMirrorToStationaryHighAuthorPriorRowsMaterial {a b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool)
    (q : Fin 8) (before : q.val<5) (x : Fin a) (y : Fin (TexEpochRecordGuideSize r*b)) :
    texActualMirrorToStationaryHighAuthorTableMaterial G hg recordEnd q x y=
      texEpochActualMirrorToStationaryLeftTable hg q x y := by
  let one:=texEpochActualBLeftOneTable (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let seek:=texEpochActualBLeftSeekTable (a:=a) (texEpochRecordLeftRead (b:=b) hg)
  let first:=phaseSpliceTable one seek (1:Fin 2) (0:Fin 2)
  let second:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
  let author:=texActualStationaryHighAuthorReverseSeekTableMaterial (a:=a) (b:=b) G hg recordEnd
  have old : q.val<6 := by omega
  have notGate : (⟨q.val,old⟩ : Fin 6)≠5 := by
    intro eq
    have e:=congrArg Fin.val eq
    change q.val=5 at e
    omega
  change phaseSpliceTable second author (5:Fin 6) (0:Fin 2) q x y=
    phaseSpliceTable second seek (5:Fin 6) (0:Fin 2) q x y
  simp only [phaseSpliceTable,dite_eq_left old,ite_eq_right notGate]

/-- Exact actual previous mirror-to-D paid clock, plus the new
literal high chart from independent physical RecordEnd. The old
and new runs agree byte-for-byte through the first reached D-high
at the original clock span+2. The new final scan writes only
the authorized dedicated guide; no extra ticks or modes. -/
theorem texActualMirrorToStationaryHighAuthorMeasuredMaterial {a b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (S : Int) (L span : Nat) (sp : 0<span) (entry : c.state=0)
    (atHigh : c.headB=S+Int.ofNat (4*L+1+span))
    (localChart : ∀ i<span,
      texEpochRecordLeftRead hg (c.tapeB (S+Int.ofNat (4*L+1+i)))=decide (i=0))
    (stationaryChart : ∀ i≤4*L,
      texEpochRecordLeftRead hg (c.tapeB (S+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4*L,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg)
      (c.tapeB (S+Int.ofNat i)))=decide (i=4*L))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L+1+span,ownsB (S+Int.ofNat i))
    (grant : ∀ i≤4*L,writesB (S+Int.ofNat i)) :
    let T:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=a) G hg recordEnd
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let paid:=span+4*L+3
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 7 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=S ∧ out.tapeA=c.tapeA ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (out.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead G hg (out.tapeB z) j=
        texEpochLaneGuideRead G hg (c.tapeB z) j) ∧
    (∀ z,(∀ i≤4*L,z≠S+Int.ofNat i) → out.tapeB z=c.tapeB z) ∧
    (∀ t≤1+span+1,run T seed t=run (texEpochActualMirrorToStationaryLeftTable hg) seed t) := by
  intro T seed paid out
  let one:=texEpochActualBLeftOneTable (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let seek : Table 2 a (TexEpochRecordGuideSize r*b):=texEpochActualBLeftSeekTable (a:=a) (texEpochRecordLeftRead (b:=b) hg)
  let v : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L+1+(span-1))⟩
  let w : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L+1)⟩
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L)⟩
  have h1 : c.headB-1=v.headB := by rw [atHigh]; change _=S+Int.ofNat (4*L+1+(span-1)); simp only [Int.ofNat_eq_natCast]; omega
  have bHigh : ownsB c.headB := by rw [atHigh]; exact lease _ (Nat.le_refl _)
  have bFirst : ownsB (c.headB-1) := by rw [h1]; exact lease _ (by omega)
  have first:=texEpochActualBLeftOne c entry ownsA ownsB park bHigh bFirst
  rw [h1] at first
  have addr (i : Nat) (hi : i<span) : v.headB-Int.ofNat i=S+Int.ofNat (4*L+1+(span-1-i)) := by
    change S+Int.ofNat (4*L+1+(span-1))-Int.ofNat i=_
    simp only [Int.ofNat_eq_natCast]
    omega
  have vChart (i : Nat) (hi : i<span) :
      texEpochRecordLeftRead hg (v.tapeB (v.headB-Int.ofNat i))=decide (i+1=span) := by
    rw [addr i hi]
    exact (localChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have vLease (i : Nat) (hi : i<span) : ownsB (v.headB-Int.ofNat i) := by
    rw [addr i hi]
    exact lease _ (by omega)
  have second:=texEpochActualBLeftSeek (texEpochRecordLeftRead hg) v span sp rfl vChart ownsA ownsB park vLease
  have h2 : v.headB-Int.ofNat (span-1)=w.headB := by
    rw [addr _ (by omega),Nat.sub_self]
  rw [h2] at second
  let A:=phaseSpliceTable one seek (1:Fin 2) (0:Fin 2)
  have joinedA:=readOnlyBankAppend one seek c 1 span (1:Fin 2) 0 1 c.headA v.headB
    c.headA w.headB ownsA ownsB first second sp
  have h3 : w.headB-1=x.headB := by change S+Int.ofNat (4*L+1)-1=S+Int.ofNat (4*L); simp only [Int.ofNat_eq_natCast]; omega
  have wRead : ownsB w.headB := lease _ (by omega)
  have xRead : ownsB (w.headB-1) := by rw [h3]; exact lease _ (by omega)
  have third:=texEpochActualBLeftOne w rfl ownsA ownsB park wRead xRead
  rw [h3] at third
  let B:=phaseSpliceTable A one (3:Fin 4) (0:Fin 2)
  have joinedB:=readOnlyBankAppend A one (phaseSpliceOldCfg 2 c) (1+span) 1
    (3:Fin 4) 0 1 c.headA w.headB c.headA x.headB ownsA ownsB joinedA third (by decide)
  let oldSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
  let prePaid:=1+span+1
  let author:=texActualStationaryHighAuthorReverseSeekTableMaterial (a:=a) (b:=b) G hg recordEnd
  have preEnd : run B oldSeed prePaid=⟨5,c.tapeA,c.tapeB,c.headA,x.headB⟩ := joinedB.2.1
  have preCut : TexEpochMeasuredBankCut B oldSeed prePaid 5 ownsA ownsB :=
    ⟨joinedB.1,congrArg Configuration.state preEnd,joinedB.2.2⟩
  have xExact : phaseSpliceView (0:Fin 2) (run B oldSeed prePaid)=x := by
    rw [preEnd]
    rfl
  have xAddr (i : Nat) (hi : i≤4*L) :
      x.headB-Int.ofNat i=S+Int.ofNat (4*L-i) := by
    change S+Int.ofNat (4*L)-Int.ofNat i=_
    simp only [Int.ofNat_eq_natCast]
    omega
  have xChart (i : Nat) (hi : i≤4*L) :
      texEpochRecordLeftRead hg (x.tapeB (x.headB-Int.ofNat i))=decide (i=4*L) := by
    rw [xAddr i hi]
    exact (stationaryChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have xEndChart (i : Nat) (hi : i≤4*L) :
      recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (x.headB-Int.ofNat i)))=decide (i=0) := by
    rw [xAddr i hi]
    exact (endChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  let writeSpan:=fun z : Int=>writesB z ∧ ∃ i≤4*L,z=S+Int.ofNat i
  have xLease (i : Nat) (hi : i≤4*L) : ownsB (x.headB-Int.ofNat i) ∧ writeSpan (x.headB-Int.ofNat i) := by
    rw [xAddr i hi]
    exact ⟨lease _ (by omega),grant _ (Nat.sub_le _ _),⟨_,Nat.sub_le _ _,rfl⟩⟩
  obtain ⟨early,hit,atA,atB,visit,held,high,outside⟩:=
    texActualStationaryHighAuthorReverseSeekMeasuredMaterial G hg recordEnd x L rfl xChart xEndChart
      ownsA ownsB writeSpan park xLease
  let localOut:=run author x (4*L+1)
  have localCut : TexEpochMeasuredBankCut author x (4*L+1) 1 ownsA ownsB :=
    ⟨fun t ht bad=>by rw [early t ht] at bad; exact (by decide : (0:Fin 2)≠1) bad,
      hit,fun t ht=>⟨(visit t ht).2.1,(visit t ht).2.2⟩⟩
  have exactCut : TexEpochMeasuredBankCut author
      (phaseSpliceView (0:Fin 2) (run B oldSeed prePaid)) (4*L+1) 1 ownsA ownsB := by
    rw [xExact]; exact localCut
  obtain ⟨whole,ending⟩:=texEpochMeasuredBankAppend B author oldSeed prePaid (4*L+1)
    (5:Fin 6) 0 1 ownsA ownsB preCut exactCut (by omega)
  have bill : prePaid+(4*L+1)=paid := by dsimp [prePaid,paid]; omega
  have endPose : out=phaseSpliceNewCfg 6 localOut := by
    change run (phaseSpliceTable B author (5:Fin 6) (0:Fin 2))
      (phaseSpliceOldCfg 2 oldSeed) paid=_
    rw [←bill,ending,xExact]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←bill]
    exact whole
  · rw [endPose]; exact atA
  · rw [endPose]
    change localOut.headB=S
    rw [atB]
    change S+Int.ofNat (4*L)-Int.ofNat (4*L)=S
    omega
  · rw [endPose]
    exact (visit _ le_rfl).1
  · intro i hi
    rw [endPose]
    have h:=high (4*L-i) (Nat.sub_le _ _)
    rw [xAddr _ (Nat.sub_le _ _),show 4*L-(4*L-i)=i by omega] at h
    exact h.trans (decide_eq_decide.mpr (by omega))
  · intro z
    rw [endPose]
    exact held _ le_rfl z
  · intro z away
    rw [endPose]
    exact outside _ le_rfl z (fun h=>by obtain ⟨i,hi,eq⟩:=h.2; exact away i hi eq)
  · intro t ht
    have beforeNew:=runPhaseSpliceAtFirst B author (5:Fin 6) (0:Fin 2)
      oldSeed prePaid preCut.hit preCut.first
    have beforeOld:=runPhaseSpliceAtFirst B seek (5:Fin 6) (0:Fin 2)
      oldSeed prePaid preCut.hit preCut.first
    exact (beforeNew.1 t ht).trans (beforeOld.1 t ht).symm

end TwoTapes.Physical.Preparation
