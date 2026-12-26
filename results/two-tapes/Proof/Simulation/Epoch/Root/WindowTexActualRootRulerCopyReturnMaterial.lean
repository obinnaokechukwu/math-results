module
public import WindowTexActualRootBDirectionalSweepMaterial
public import WindowUnaryRulerSingleCopyMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- B master copies to temporary A ruler, then both heads return
along the still protected source low bit. Four fixed states,
exact 2N physical ticks. This same actual copy is used by
positive opening and next-epoch doubling; no extra ruler input. -/
def texActualRootRulerCopyReturnTableMaterial {a b p : Nat} (D : RulerDoubleCodec b a p) : Table 4 a b :=
  texActualRootSwapTableMaterial (phaseSpliceTable (rulerSingleCopyTable D)
    (signedRulerDriveTable D.lowA .left .left false) 1 0)

theorem texActualRootRulerCopyReturnMaterial {a b p : Nat} (D : RulerDoubleCodec b a p)
    (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : rulerSourceCertified D N (texActualRootSwapCfgMaterial c))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootRulerCopyReturnTableMaterial D
    let seed:=phaseSpliceOldCfg 2 c
    let R:=run T seed
    let out:=R (N+N)
    TexEpochMeasuredBankCut T seed (N+N) 3 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤N+N,(R t).tapeB=c.tapeB ∧ ∀ z,D.keptB ((R t).tapeA z)=D.keptB (c.tapeA z)) ∧
    (∀ i<N,D.lowB (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      D.highB (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=N)) :=by
  intro T seed R out
  let d:=texActualRootSwapCfgMaterial c
  let U:=rulerSingleCopyTable D
  let V:=signedRulerDriveTable D.lowA (b:=a) .left .left false
  let X:=run U d N
  let q:=phaseSpliceView (0:Fin 2) X
  let W:=phaseSpliceTable U V 1 0
  let S:=run W (phaseSpliceOldCfg 2 d)
  obtain ⟨frames,early,hit⟩:=rulerSingleCopyMeasured D N d positive entry chart
    ownsB ownsA writesA grantB grantA
  have F:=(frames N (Nat.le_refl _)).1
  have first : TexEpochMeasuredBankCut U d N 1 ownsB ownsA :=by
    refine ⟨?_,hit,?_⟩
    · intro t ht
      have state:=early t ht
      intro bad
      exact (show (0:Fin 2)≠1 from by decide) (state.symm.trans bad)
    · intro t ht
      exact ⟨(frames t ht).2.1,(frames t ht).2.2.1⟩
  have sourceA : q.tapeA=d.tapeA:=F.heldA
  have sourceB : q.tapeB=X.tapeB:=rfl
  have aHigh : q.headA=d.headA+Int.ofNat (N-1):=by
    have h:=F.atA
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at h
    exact h
  have bHigh : q.headB=d.headB+Int.ofNat (N-1):=by
    have h:=F.atB
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at h
    exact h
  have backA (i : Nat) (hi : i<N):
      signedRulerAddress q.headA .left i=d.headA+Int.ofNat (N-1-i):=by
    have cast : Int.ofNat (N-1-i)=Int.ofNat (N-1)-Int.ofNat i:=Int.ofNat_sub (by omega)
    rw [aHigh,cast]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    omega
  have backB (i : Nat) (hi : i<N):
      signedRulerAddress q.headB .left i=d.headB+Int.ofNat (N-1-i):=by
    have cast : Int.ofNat (N-1-i)=Int.ofNat (N-1)-Int.ofNat i:=Int.ofNat_sub (by omega)
    rw [bHigh,cast]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    omega
  obtain ⟨pre,done,visits⟩:=signedRulerDriveRun D.lowA .left .left false q N positive rfl
    (fun i hi=>by
      rw [sourceA,backA i hi]
      exact (chart.1 _ (by omega)).trans (decide_eq_decide.mpr (by omega)))
    ownsB ownsA (fun i hi=>by rw [backA i hi]; exact grantB _ (by omega))
    (fun i hi=>by
      change i≤N-1 at hi
      rw [backB i (by omega)]
      exact (grantA _ (by omega)).1)
  change run V q N=⟨1,q.tapeA,q.tapeB,signedRulerAddress q.headA .left (N-1),
    signedRulerAddress q.headB .left (N-1)⟩ at done
  have final : run V q N=⟨1,d.tapeA,X.tapeB,d.headA,d.headB⟩ :=by
    rw [done,sourceA,sourceB,backA (N-1) (by omega),backB (N-1) (by omega),Nat.sub_self]
    rw [show d.headA+Int.ofNat 0=d.headA from Int.add_zero _,show d.headB+Int.ofNat 0=d.headB from Int.add_zero _]
  have second : TexEpochMeasuredBankCut V q N 1 ownsB ownsA :=by
    refine ⟨?_,congrArg (fun x=>x.state) final,visits⟩
    · intro t ht bad
      have e:=congrArg (fun x=>x.state) (pre t ht)
      change (run V q t).state=0 at e
      rw [bad] at e
      exact (show (1:Fin 2)≠0 from by decide) e
  obtain ⟨cut,joinEnd⟩:=texEpochMeasuredBankAppend U V d N N 1 0 1 ownsB ownsA first second positive
  have joined:=runPhaseSpliceAtFirst U V 1 0 d N first.hit first.first
  have both (t : Nat) : texActualRootSwapCfgMaterial (R t)=S t:=texActualRootSwapRunMaterial W seed t
  have endS : S (N+N)=⟨3,d.tapeA,X.tapeB,d.headA,d.headB⟩ :=by
    change S (N+N)=phaseSpliceNewCfg 2 ⟨1,d.tapeA,X.tapeB,d.headA,d.headB⟩
    exact joinEnd.trans (congrArg (phaseSpliceNewCfg 2) final)
  have finish : texActualRootSwapCfgMaterial out=⟨3,d.tapeA,X.tapeB,d.headA,d.headB⟩ :=(both (N+N)).trans endS
  have every (t : Nat) (ht : t≤N+N) :
      (S t).tapeA=d.tapeA ∧ ∀ z,D.keptB ((S t).tapeB z)=D.keptB (d.tapeB z) :=by
    by_cases old : t≤N
    · have eq : S t=phaseSpliceOldCfg 2 (run U d t):=joined.1 t old
      rw [eq]
      exact ⟨(frames t old).1.heldA,(frames t old).2.2.2.2⟩
    · let i:=t-N
      have idx : 0<i ∧ i≤N:=by dsimp only [i]; omega
      have eq : S t=phaseSpliceNewCfg 2 (run V q i):=by
        have e:=joined.2 (i-1)
        rw [show i-1+1=i from by omega,show N+i=t from by dsimp only [i]; omega] at e
        exact e
      rw [eq]
      by_cases last : i=N
      · rw [last,final]
        exact ⟨rfl,(frames N (Nat.le_refl _)).2.2.2.2⟩
      · have e:=pre i (Nat.lt_of_le_of_ne idx.2 last)
        change run V q i=_ at e
        rw [e]
        exact ⟨sourceA,(frames N (Nat.le_refl _)).2.2.2.2⟩
  have sameA : out.tapeA=X.tapeB:=congrArg (fun x=>x.tapeB) finish
  refine ⟨⟨?_,congrArg (fun x=>x.state) finish,?_⟩,
    congrArg (fun x=>x.headB) finish,congrArg (fun x=>x.headA) finish,?_,?_⟩
  · intro t ht bad
    apply cut.first t ht
    exact (congrArg (fun x=>x.state) (both t).symm).trans bad
  · intro t ht
    have v:=cut.visited t ht
    have aa:=congrArg (fun x=>x.headB) (both t)
    have bb:=congrArg (fun x=>x.headA) (both t)
    exact ⟨by change ownsA (texActualRootSwapCfgMaterial (R t)).headB; rw [aa]; exact v.2,
      by change ownsB (texActualRootSwapCfgMaterial (R t)).headA; rw [bb]; exact v.1⟩
  · intro t ht
    have f:=every t ht
    have aa:=congrArg (fun x=>x.tapeA) (both t)
    have bb:=congrArg (fun x=>x.tapeB) (both t)
    refine ⟨aa.trans f.1,?_⟩
    intro z
    exact (congrArg D.keptB (congrFun bb z)).trans (f.2 z)
  · intro i hi
    rw [sameA]
    have e : X.tapeB (c.headA+Int.ofNat i)=D.putB (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=N)) :=
      F.written i hi
    rw [e]
    exact ⟨D.outLow _ _ _,D.outHigh _ _ _⟩

end TwoTapes.Physical.Preparation
