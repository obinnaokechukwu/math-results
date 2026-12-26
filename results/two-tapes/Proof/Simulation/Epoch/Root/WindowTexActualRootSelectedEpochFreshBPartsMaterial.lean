module
public import WindowTexActualRootSelectedFreshGuideCodecMaterial
public import WindowTexActualRootFreshGuideMeasuredMaterial
public import WindowTexActualRootMasterToScratchCodecMaterial
public import WindowTexActualRootRulerCopyReturnMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Four real ruler traversals with the current selected physical B
carrier, followed by the actual high-producing row and rewind. The
fresh independent left guide and temporary last-lane right high are
both authored from arbitrary old guides. No stale bit or performed
future scan is a premise. The exact original nested B is retained
at every prefix, including the actual terminal. -/
theorem texActualRootSelectedFreshGuideMeasuredMaterial {a p b k h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (N : Nat) (positive : 0<N)
    (lowA highA : Fin a→Bool)
    (c : Configuration 10 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry : c.state=0)
    (lowChart : ∀ i<N,lowA (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<N,highA (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=N))
    (ownsA ownsB writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let G:=texActualRootSelectedFreshGuideCodecMaterial hp hd hh hr hg D
    let T:=texActualRootFreshGuideAuthorTableMaterial G lowA highA
    let R:=run T c
    let paid:=11*N+2
    let out:=R paid
    (∀ t<paid,(R t).state≠9) ∧ out.state=9 ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ i≤4*N,texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) ∧
    paid≤13*N := by
  intro G T R paid out
  let ready:=texActualRootFreshGuideCompletedTapeMaterial G c.tapeB c.headB N
  let clear:=texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB
  obtain ⟨paint,back,stamp,rewind,early,done,visits,_,_,_,_,payload,exterior⟩:=
    texActualRootFreshGuideAuthorRunMaterial G N positive lowA highA c entry lowChart highChart
      ownsA ownsB writesB grantA (fun i hi=>(grantB i hi).1) (fun i hi=>(grantB i hi).2)
  change (∀ (p : Fin 4) i,i<N → R (2*p.val*N+i)=
    ⟨texActualRootFreshGuidePaintModeMaterial p,c.tapeA,clear (p.val*N+i),
      c.headA+Int.ofNat i,c.headB+Int.ofNat (p.val*N+i)⟩) at paint
  change (∀ (p : Fin 3) r,r<N → R ((2*p.val+1)*N+r)=
    ⟨texActualRootFreshGuideBackAModeMaterial p,c.tapeA,clear ((p.val+1)*N),
      c.headA+Int.ofNat (N-1-r),c.headB+Int.ofNat ((p.val+1)*N)⟩) at back
  change R (7*N)=⟨7,c.tapeA,clear (4*N),c.headA+Int.ofNat (N-1),c.headB+Int.ofNat (4*N)⟩ at stamp
  change (∀ r≤4*N,R (7*N+1+r)=
    ⟨8,c.tapeA,ready,c.headA+Int.ofNat (N-1-r),c.headB+Int.ofNat (4*N-r)⟩) at rewind
  change R paid=⟨9,c.tapeA,ready,c.headA,c.headB⟩ at done
  have bEq : out.tapeB=ready :=congrArg (fun q=>q.tapeB) done
  have aEq : out.headA=c.headA :=congrArg (fun q=>q.headA) done
  have posB : out.headB=c.headB :=congrArg (fun q=>q.headB) done
  have clearRaw (n : Nat) (z : Int) :
      stationarySlotOld (texEpochRecordGuidePos hg) (clear n z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) := by
    unfold clear texActualRootFreshGuideClearedPrefixMaterial
    by_cases h : c.headB≤z ∧ z<c.headB+Int.ofNat n
    · rw [ite_eq_left h]
      exact G.rawPut _ _
    · rw [ite_eq_right h]
  have everyA (t : Nat) (ht : t≤paid) : (R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases terminal : t=paid
    · rw [terminal,done]
      exact ⟨rfl,by simpa using grantA 0 positive,by simpa using (grantB 0 (Nat.zero_le _)).1⟩
    · have before : t<paid :=Nat.lt_of_le_of_ne ht terminal
      refine ⟨?_,(visits t before).1,(visits t before).2⟩
      cases texActualRootFreshGuideClockCoverMaterial N t before with
      | paint p i hi clock => rw [clock,paint p i hi]
      | back p r hr clock => rw [clock,back p r hr]
      | stamp clock => rw [clock,stamp]
      | rewind r hr clock => rw [clock,rewind r hr]
  have everyRaw (t : Nat) (ht : t≤paid) (z : Int) :
      stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) := by
    by_cases terminal : t=paid
    · rw [terminal,done]
      exact (payload z).1
    · have before : t<paid :=Nat.lt_of_le_of_ne ht terminal
      cases texActualRootFreshGuideClockCoverMaterial N t before with
      | paint p i hi clock => rw [clock,paint p i hi]; exact clearRaw _ z
      | back p r hr clock => rw [clock,back p r hr]; exact clearRaw _ z
      | stamp clock => rw [clock,stamp]; exact clearRaw _ z
      | rewind r hr clock => rw [clock,rewind r hr]; exact (payload z).1
  have word (i : Nat) (hi : i≤4*N) :
      out.tapeB (c.headB+Int.ofNat i)=texActualRootSelectedFreshGuidePutMaterial D hg
        (c.tapeB (c.headB+Int.ofNat i)) (if i=4*N then 2 else if i=0 then 1 else 0) := by
    rw [bEq]
    unfold ready texActualRootFreshGuideCompletedTapeMaterial
    by_cases edge : i=4*N
    · subst i
      rw [overwrite,ite_eq_left rfl,ite_eq_left rfl]
      rfl
    · have lt : i<4*N:=Nat.lt_of_le_of_ne hi edge
      have neq : c.headB+Int.ofNat i≠c.headB+Int.ofNat (4*N) := by
        intro same
        exact edge (Int.ofNat.inj (Int.add_left_cancel same))
      have inside : c.headB≤c.headB+Int.ofNat i ∧ c.headB+Int.ofNat i<c.headB+Int.ofNat (4*N) := by
        have nonneg : 0≤Int.ofNat i:=Int.natCast_nonneg i
        have cast : Int.ofNat i<Int.ofNat (4*N):=Int.ofNat_lt.mpr lt
        constructor <;> omega
      rw [overwrite,ite_eq_right neq,ite_eq_right edge]
      unfold texActualRootFreshGuideClearedPrefixMaterial
      rw [ite_eq_left inside]
      by_cases first : i=0
      · subst i
        simp [texActualRootFreshGuideStoreMaterial,G,texActualRootSelectedFreshGuideCodecMaterial]
      · have notFirst : c.headB+Int.ofNat i≠c.headB := by
          intro same
          apply first
          apply Int.ofNat.inj
          apply Int.add_left_cancel (a:=c.headB)
          calc
            c.headB+Int.ofNat i=c.headB:=same
            _=c.headB+Int.ofNat 0:=by simp
        rw [ite_eq_right notFirst,ite_eq_right first]
        rfl
  refine ⟨early,congrArg (fun q=>q.state) done,aEq,posB,everyA,everyRaw,?_,?_,?_⟩
  · intro i hi
    rw [word i hi]
    have f:=texActualRootSelectedFreshGuidePutFieldsMaterial D hg (c.tapeB (c.headB+Int.ofNat i))
      (if i=4*N then 2 else if i=0 then 1 else 0)
    refine ⟨?_,?_,f.2.2.1⟩
    · rw [f.1]
      by_cases e : i=4*N
      · have nz : i≠0:=by omega
        have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=2 :=ite_eq_left e
        exact (congrArg rulerLowBit tag).trans ((show rulerLowBit (2:Fin 4)=false from rfl).trans (decide_eq_false nz).symm)
      · by_cases zero : i=0
        · have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=1 :=
            (ite_eq_right e).trans (ite_eq_left zero)
          exact (congrArg rulerLowBit tag).trans ((show rulerLowBit (1:Fin 4)=true from rfl).trans (decide_eq_true zero).symm)
        · have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=0 :=
            (ite_eq_right e).trans (ite_eq_right zero)
          exact (congrArg rulerLowBit tag).trans ((show rulerLowBit (0:Fin 4)=false from rfl).trans (decide_eq_false zero).symm)
    · rw [f.2.1]
      by_cases e : i=4*N
      · have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=2 :=ite_eq_left e
        exact (congrArg rulerHighBit tag).trans ((show rulerHighBit (2:Fin 4)=true from rfl).trans (decide_eq_true e).symm)
      · by_cases zero : i=0
        · have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=1 :=
            (ite_eq_right e).trans (ite_eq_left zero)
          exact (congrArg rulerHighBit tag).trans ((show rulerHighBit (1:Fin 4)=false from rfl).trans (decide_eq_false e).symm)
        · have tag : (if i=4*N then (2:Fin 4) else if i=0 then 1 else 0)=0 :=
            (ite_eq_right e).trans (ite_eq_right zero)
          exact (congrArg rulerHighBit tag).trans ((show rulerHighBit (0:Fin 4)=false from rfl).trans (decide_eq_false e).symm)
  · intro z off
    rw [bEq]
    exact exterior z off
  · dsimp only [paid]
    omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Native local measured components of the positive opener. Each
cut is produced from the actual master and measured fresh guide bank,
before composing their real paid rows. -/
theorem texActualRootSelectedEpochFreshBPartsMaterial {a base p h k : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let C:=texActualRootMasterToScratchCodecMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hr hg
    let G:=texActualRootSelectedFreshGuideCodecMaterial hp hd hh hr hg D
    let lowA:=fun w=>rulerLowBit (texActualRootScratchRulerReadMaterial ha hA hp w)
    let highA:=fun w=>rulerHighBit (texActualRootScratchRulerReadMaterial ha hA hp w)
    let U:=texActualRootRulerCopyReturnTableMaterial C
    let V:=texActualRootFreshGuideAuthorTableMaterial G lowA highA
    let c0:=phaseSpliceOldCfg 2 c
    let X:=run U c0 (N+N)
    let d:=phaseSpliceView (0:Fin 10) X
    let S:=run V d
    TexEpochMeasuredBankCut U c0 (N+N) 3 ownsA ownsB ∧
    TexEpochMeasuredBankCut V d (11*N+2) 9 ownsA ownsB ∧
    (S (11*N+2)).headA=c.headA ∧ (S (11*N+2)).headB=c.headB ∧
    (∀ t≤N+N,∀ z,
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((run U c0 t).tapeA z)=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z) ∧
      stationarySlotOld (texEpochRecordGuidePos hg) ((run U c0 t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤11*N+2,∀ z,
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((S t).tapeA z)=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z) ∧
      stationarySlotOld (texEpochRecordGuidePos hg) ((S t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ i≤4*N,texEpochRecordLeftRead hg ((S (11*N+2)).tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      texEpochLaneGuideRead D hg ((S (11*N+2)).tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg ((S (11*N+2)).tapeB (c.headB+Int.ofNat i)) j=false) :=by
  intro C G lowA highA U V c0 X d S
  have real : rulerSourceCertified C N (texActualRootSwapCfgMaterial c) :=
    ⟨fun i hi=>(chart i hi).1,fun i hi=>(chart i hi).2⟩
  obtain ⟨first,xA,xB,xHeld,xChart⟩:=texActualRootRulerCopyReturnMaterial C c N positive entry real
    ownsA ownsB writesA grantA (fun i hi=>(grantB i (by omega)).1)
  have dA : d.headA=c.headA:=xA
  have dB : d.headB=c.headB:=xB
  have dHeld : d.tapeB=c.tapeB:=(xHeld (N+N) (Nat.le_refl _)).1
  have dKept (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (d.tapeA z)=
    texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z):=(xHeld (N+N) (Nat.le_refl _)).2 z
  have lo (i : Nat) (hi : i<N) : lowA (d.tapeA (d.headA+Int.ofNat i))=decide (i=0) :=by
    rw [dA]
    exact (xChart i hi).1
  have high (i : Nat) (hi : i<N) : highA (d.tapeA (d.headA+Int.ofNat i))=decide (i+1=N) :=by
    rw [dA]
    exact (xChart i hi).2
  obtain ⟨earlier,hit,a,b,heldA,heldB,guides,_,_⟩:=
    texActualRootSelectedFreshGuideMeasuredMaterial hp hd hh hr hg D N positive lowA highA d rfl lo high ownsA ownsB writesB
      (fun i hi=>by rw [dA]; exact (grantA i hi).1) (fun i hi=>by rw [dB]; exact grantB i hi)
  have second : TexEpochMeasuredBankCut V d (11*N+2) 9 ownsA ownsB:=
    ⟨earlier,hit,fun t ht=>⟨(heldA t ht).2.1,(heldA t ht).2.2⟩⟩
  refine ⟨first,second,a.trans dA,b.trans dB,?_,?_,?_⟩
  · intro t ht z
    have f:=xHeld t ht
    exact ⟨f.2 z,congrArg (stationarySlotOld (texEpochRecordGuidePos hg)) (congrFun f.1 z)⟩
  · intro t ht z
    have haHeld : (S t).tapeA=d.tapeA:=(heldA t ht).1
    have hbHeld : stationarySlotOld (texEpochRecordGuidePos hg) ((S t).tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (d.tapeB z):=heldB t ht z
    rw [haHeld,hbHeld,dHeld]
    exact ⟨dKept z,rfl⟩
  · intro i hi
    rw [←dB]
    exact guides i hi

end TwoTapes.Physical.Preparation
