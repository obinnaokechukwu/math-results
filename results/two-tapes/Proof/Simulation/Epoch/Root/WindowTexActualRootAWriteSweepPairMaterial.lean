module
public import WindowTexActualRootAWriteStrokeMaterial
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Consecutive actual writes concatenate without reading any
already-written cell. This is the exact contiguous tape model,
not idempotence or an extra assumed freshness invariant. -/
theorem texActualRootAWritePrefixAppendMaterial {a : Nat} (put : Fin a→Fin a)
    (w : Int→Fin a) (base : Int) (n m : Nat) :
    texActualRootAWritePrefixMaterial put (texActualRootAWritePrefixMaterial put w base n)
      (base+Int.ofNat n) m=texActualRootAWritePrefixMaterial put w base (n+m) :=by
  funext z
  have cast : Int.ofNat (n+m)=Int.ofNat n+Int.ofNat m:=Int.natCast_add _ _
  have nn : 0≤Int.ofNat n:=Int.natCast_nonneg _
  have mn : 0≤Int.ofNat m:=Int.natCast_nonneg _
  unfold texActualRootAWritePrefixMaterial
  by_cases old : base≤z ∧ z<base+Int.ofNat n
  · have next : ¬(base+Int.ofNat n≤z ∧ z<base+Int.ofNat n+Int.ofNat m):=by omega
    have whole : base≤z ∧ z<base+Int.ofNat (n+m):=by rw [cast]; omega
    rw [ite_eq_right next,ite_eq_left old,ite_eq_left whole]
  · by_cases next : base+Int.ofNat n≤z ∧ z<base+Int.ofNat n+Int.ofNat m
    · have whole : base≤z ∧ z<base+Int.ofNat (n+m):=by rw [cast]; omega
      rw [ite_eq_left next,ite_eq_right old,ite_eq_left whole]
    · have whole : ¬(base≤z ∧ z<base+Int.ofNat (n+m)):=by rw [cast]; omega
      rw [ite_eq_right next,ite_eq_right old,ite_eq_right whole]

def texActualRootAWriteSweepPairTableMaterial {a b : Nat} (low high : Fin b→Bool) (put : Fin a→Fin a) : Table 4 a b :=
  phaseSpliceTable (texActualRootAWriteStrokeTableMaterial high .right put)
    (texActualRootAWriteStrokeTableMaterial low .left put) 1 0

/-- Two actual write strokes with the same retained B ruler.
The A region is freshly painted through 2N consecutive cells.
B returns to its original position with its entire tape unchanged. -/
theorem texActualRootAWriteSweepPairMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i≤N+N,ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i))
    (writeA : ∀ i<N+N,writesA (c.headA+Int.ofNat i)) :
    let T:=texActualRootAWriteSweepPairTableMaterial low high put
    let seed:=phaseSpliceOldCfg 2 c
    let R:=run T seed
    let out:=R (N+N)
    TexEpochMeasuredBankCut T seed (N+N) 3 ownsA ownsB ∧
    out.headA=c.headA+Int.ofNat (N+N) ∧ out.headB=c.headB ∧
    out.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA (N+N) ∧
    (∀ t≤N+N,(R t).tapeB=c.tapeB ∧
      (R t).tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA t) :=by
  intro T seed R out
  let U:=texActualRootAWriteStrokeTableMaterial high .right put
  let V:=texActualRootAWriteStrokeTableMaterial low .left put
  let X:=run U c N
  let d:=phaseSpliceView (0:Fin 2) X
  let S:=run V d
  let W:=texActualRootAWritePrefixMaterial put c.tapeA c.headA
  have addr (i : Nat) : signedRulerAddress c.headB .right i=c.headB+Int.ofNat i:=by simp [signedRulerAddress,Motion.delta]
  obtain ⟨first,pre,_⟩:=texActualRootAWriteStrokeMeasuredMaterial high .right put c N positive entry
    (fun i hi=>by rw [addr]; exact (chart i hi).2)
    ownsA ownsB writesA (fun i hi=>grantA i (by omega))
    (fun i hi=>by rw [addr]; exact grantB i hi) (fun i hi=>writeA i (by omega))
  have firstEnd : X=⟨1,W N,c.tapeB,c.headA+Int.ofNat N,c.headB+Int.ofNat (N-1)⟩:=by
    change run U c N=_
    have f:=pre N (Nat.le_refl _)
    change run U c N=⟨if N=N then 1 else 0,W N,c.tapeB,c.headA+Int.ofNat N,
      signedRulerAddress c.headB .right (min N (N-1))⟩ at f
    rw [f,ite_eq_left rfl,Nat.min_eq_right (Nat.sub_le _ _),addr]
  have dA : d.headA=c.headA+Int.ofNat N:=congrArg (fun x=>x.headA) firstEnd
  have dB : d.headB=c.headB+Int.ofNat (N-1):=congrArg (fun x=>x.headB) firstEnd
  have dTapeA : d.tapeA=W N:=congrArg (fun x=>x.tapeA) firstEnd
  have dTapeB : d.tapeB=c.tapeB:=congrArg (fun x=>x.tapeB) firstEnd
  have back (i : Nat) (hi : i<N) : signedRulerAddress d.headB .left i=c.headB+Int.ofNat (N-1-i) :=by
    have cast : Int.ofNat (N-1-i)=Int.ofNat (N-1)-Int.ofNat i:=Int.ofNat_sub (by omega)
    rw [dB,cast]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    omega
  have nextA (i : Nat) : d.headA+Int.ofNat i=c.headA+Int.ofNat (N+i) :=by
    rw [dA,show Int.ofNat (N+i)=Int.ofNat N+Int.ofNat i from Int.natCast_add _ _,Int.add_assoc]
  obtain ⟨second,post,_⟩:=texActualRootAWriteStrokeMeasuredMaterial low .left put d N positive rfl
    (fun i hi=>by
      rw [dTapeB,back i hi]
      exact (chart _ (by omega)).1.trans (decide_eq_decide.mpr (by omega)))
    ownsA ownsB writesA (fun i hi=>by rw [nextA]; exact grantA _ (by omega))
    (fun i hi=>by rw [back i hi]; exact grantB _ (by omega))
    (fun i hi=>by rw [nextA]; exact writeA _ (by omega))
  have postFields (i : Nat) (hi : i≤N) : (S i).tapeB=c.tapeB ∧ (S i).tapeA=W (N+i) :=by
    have e:=post i hi
    change S i=_ at e
    rw [e]
    change d.tapeB=c.tapeB ∧ texActualRootAWritePrefixMaterial put d.tapeA d.headA i=W (N+i)
    rw [dTapeB,dTapeA,dA]
    exact ⟨rfl,texActualRootAWritePrefixAppendMaterial put c.tapeA c.headA N i⟩
  obtain ⟨cut,final⟩:=texEpochMeasuredBankAppend U V c N N 1 0 1 ownsA ownsB first second positive
  have endRun : out=phaseSpliceNewCfg 2 (S N):=final
  have endA : (S N).headA=c.headA+Int.ofNat (N+N):=by
    have e:=congrArg (fun x=>x.headA) (post N (Nat.le_refl _))
    exact e.trans (nextA N)
  have endB : (S N).headB=c.headB:=by
    have e:=congrArg (fun x=>x.headB) (post N (Nat.le_refl _))
    change (S N).headB=signedRulerAddress d.headB .left (min N (N-1)) at e
    rw [Nat.min_eq_right (Nat.sub_le _ _),back (N-1) (by omega),Nat.sub_self] at e
    exact e.trans (Int.add_zero _)
  have joined:=runPhaseSpliceAtFirst U V 1 0 c N first.hit first.first
  refine ⟨cut,(congrArg (fun x=>x.headA) endRun).trans endA,
    (congrArg (fun x=>x.headB) endRun).trans endB,
    (congrArg (fun x=>x.tapeA) endRun).trans (postFields N (Nat.le_refl _)).2,?_⟩
  intro t ht
  by_cases early : t≤N
  · have e : R t=phaseSpliceOldCfg 2 (run U c t):=joined.1 t early
    rw [e]
    exact ⟨congrArg (fun x=>x.tapeB) (pre t early),congrArg (fun x=>x.tapeA) (pre t early)⟩
  · let i:=t-N
    have pos : 0<i:=by dsimp only [i]; omega
    have cap : i≤N:=by dsimp only [i]; omega
    have clock : N+i=t:=by dsimp only [i]; omega
    have e : R t=phaseSpliceNewCfg 2 (S i):=by
      have f:=joined.2 (i-1)
      rw [show i-1+1=i from by omega,clock] at f
      exact f
    rw [e]
    exact ⟨(postFields i cap).1,(postFields i cap).2.trans (congrArg W clock)⟩

end TwoTapes.Physical.Preparation
