module
public import WindowTexActualRootRulerCopyReturnMaterial
public import WindowUnaryRulerDouble

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two-state actual stationary handoff after the ten physical
ruler-copy and double states. Its one producing tick, retained
to match the existing twelve-mode epoch bank, changes neither
physical word and is included in the exact bill. -/
def texActualRootGrowHandoffTableMaterial {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualRootGrowHandoffMaterial {a b : Nat} (c : Configuration 2 a b) (entry : c.state=0)
    (ownsA ownsB : Int→Prop) (ha : ownsA c.headA) (hb : ownsB c.headB) :
    TexEpochMeasuredBankCut texActualRootGrowHandoffTableMaterial c 1 1 ownsA ownsB ∧
    run texActualRootGrowHandoffTableMaterial c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=by
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w :=by
    funext x
    by_cases e : x=z <;> simp [overwrite,e]
  have eq : run texActualRootGrowHandoffTableMaterial c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=by
    change step texActualRootGrowHandoffTableMaterial c=_
    unfold step texActualRootGrowHandoffTableMaterial
    rw [entry,ite_eq_left rfl]
    dsimp only
    rw [echo,echo]
    simp only [Motion.delta,Int.add_zero]
  refine ⟨⟨?_,congrArg (fun x=>x.state) eq,?_⟩,eq⟩
  · intro t ht
    have zero : t=0:=by omega
    subst t
    change c.state≠1
    rw [entry]
    decide
  · intro t ht
    have casesT : t=0 ∨ t=1:=by omega
    rcases casesT with e|e
    · subst t
      exact ⟨ha,hb⟩
    · subst t
      rw [eq]
      exact ⟨ha,hb⟩

/-- Literal new selected epoch growth bank: true old master
copy and return, real native two-stream doubling, and one
paid handoff. Fixed arity twelve, not a historical numerical
identity claim. The actual next epoch ruler length is 2N. -/
def texActualRootEpochGrowRulerTableMaterial {a b p q : Nat}
    (C : RulerDoubleCodec b a p) (D : RulerDoubleCodec a b q) : Table 12 a b :=
  phaseSpliceTable (phaseSpliceTable (texActualRootRulerCopyReturnTableMaterial C)
    (rulerDoubleTable D) (3:Fin 4) (0:Fin 6)) texActualRootGrowHandoffTableMaterial (9:Fin 10) 0

theorem texActualRootEpochGrowRulerMaterial {a b p q : Nat}
    (C : RulerDoubleCodec b a p) (D : RulerDoubleCodec a b q)
    (lowMatch : ∀ w,C.lowB w=D.lowA w) (highMatch : ∀ w,C.highB w=D.highA w)
    (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : rulerSourceCertified C N (texActualRootSwapCfgMaterial c))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i<2*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootEpochGrowRulerTableMaterial C D
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let R:=run T seed
    let paid:=(N+N)+(rulerDoubleCost N)+1
    let out:=R paid
    TexEpochMeasuredBankCut T seed paid 11 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<2*N,D.lowB (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      D.highB (out.tapeB (c.headB+Int.ofNat i))=decide (i+1=2*N)) ∧
    (∀ t≤paid,∀ z,C.keptB ((R t).tapeA z)=C.keptB (c.tapeA z) ∧
      D.keptB ((R t).tapeB z)=D.keptB (c.tapeB z)) ∧
    paid=7*N+2 :=by
  intro T seed R paid out
  let U:=texActualRootRulerCopyReturnTableMaterial C
  let V:=rulerDoubleTable D
  let c0:=phaseSpliceOldCfg 2 c
  let X:=run U c0 (N+N)
  let d:=phaseSpliceView (0:Fin 6) X
  let W:=phaseSpliceTable U V (3:Fin 4) (0:Fin 6)
  let c1:=phaseSpliceOldCfg 6 c0
  let Q:=run W c1
  let cost:=(N+N)+rulerDoubleCost N
  let Y:=run V d (rulerDoubleCost N)
  obtain ⟨first,xA,xB,xHeld,xChart⟩:=texActualRootRulerCopyReturnMaterial C c N positive entry chart
    ownsA ownsB writesA grantA (fun i hi=>(grantB i (by omega)).1)
  have dA : d.headA=c.headA:=xA
  have dB : d.headB=c.headB:=xB
  have dHeldB : d.tapeB=c.tapeB:=(xHeld (N+N) (Nat.le_refl _)).1
  have dKeptA (z : Int) : C.keptB (d.tapeA z)=C.keptB (c.tapeA z):=(xHeld (N+N) (Nat.le_refl _)).2 z
  have trueRuler : rulerSourceCertified D N d :=by
    constructor
    · intro i hi
      rw [dA,←lowMatch]
      exact (xChart i hi).1
    · intro i hi
      rw [dA,←highMatch]
      exact (xChart i hi).2
  obtain ⟨measuredPrefixes,early,hit,yA,yB,image,yChart⟩:=actualRulerDouble D N d positive rfl trueRuler ownsA ownsB writesB
    (fun i hi=>by rw [dA]; exact (grantA i hi).1)
    (fun i hi=>by rw [dB]; exact (grantB i hi).1)
    (fun i hi=>by rw [dB]; exact (grantB i hi).2)
  have second : TexEpochMeasuredBankCut V d (rulerDoubleCost N) 5 ownsA ownsB :=by
    refine ⟨early,hit,?_⟩
    intro t ht
    have f:=measuredPrefixes t ht
    exact ⟨f.2.2.2.2.1,f.2.2.2.2.2.1⟩
  have costPos : 0<rulerDoubleCost N:=by unfold rulerDoubleCost; omega
  obtain ⟨cut,atY⟩:=texEpochMeasuredBankAppend U V c0 (N+N) (rulerDoubleCost N) 3 0 5 ownsA ownsB first second costPos
  have tie :=runPhaseSpliceAtFirst U V (3:Fin 4) (0:Fin 6) c0 (N+N) first.hit first.first
  have endQ : Q cost=phaseSpliceNewCfg 4 Y:=atY
  let e:=phaseSpliceView (0:Fin 2) (Q cost)
  have visitsEnd:=cut.visited cost (Nat.le_refl _)
  obtain ⟨third,done⟩:=texActualRootGrowHandoffMaterial e rfl ownsA ownsB visitsEnd.1 visitsEnd.2
  obtain ⟨allCut,final⟩:=texEpochMeasuredBankAppend W texActualRootGrowHandoffTableMaterial c1 cost 1 9 0 1 ownsA ownsB cut third (by decide)
  have finalOut : out=phaseSpliceNewCfg 10 (run texActualRootGrowHandoffTableMaterial e 1):=final
  have endPose : e.headA=c.headA ∧ e.headB=c.headB :=by
    unfold e
    rw [endQ]
    exact ⟨yA.trans dA,yB.trans dB⟩
  have Qfields (t : Nat) (ht : t≤cost) (z : Int) :
      C.keptB ((Q t).tapeA z)=C.keptB (c.tapeA z) ∧ D.keptB ((Q t).tapeB z)=D.keptB (c.tapeB z) :=by
    by_cases old : t≤N+N
    · have eq : Q t=phaseSpliceOldCfg 6 (run U c0 t):=tie.1 t old
      rw [eq]
      have f:=xHeld t old
      exact ⟨f.2 z,congrArg D.keptB (congrFun f.1 z)⟩
    · let j:=t-(N+N)
      have jPos : 0<j:=by dsimp only [j]; omega
      have cap : j≤rulerDoubleCost N:=by dsimp only [j,cost] at *; omega
      have clock : (N+N)+j=t:=by dsimp only [j]; omega
      have eq : Q t=phaseSpliceNewCfg 4 (run V d j):=by
        have f:=tie.2 (j-1)
        rw [show j-1+1=j from by omega,clock] at f
        exact f
      rw [eq]
      have f:=measuredPrefixes j cap
      have aHeld : (run V d j).tapeA=d.tapeA:=f.2.2.2.2.2.2.1
      have bHeld : D.keptB ((run V d j).tapeB z)=D.keptB (d.tapeB z):=f.2.2.2.2.2.2.2.1 z
      change C.keptB ((run V d j).tapeA z)=C.keptB (c.tapeA z) ∧
        D.keptB ((run V d j).tapeB z)=D.keptB (c.tapeB z)
      rw [aHeld]
      exact ⟨dKeptA z,bHeld.trans (congrArg D.keptB (congrFun dHeldB z))⟩
  have tie2:=runPhaseSpliceAtFirst W texActualRootGrowHandoffTableMaterial (9:Fin 10) (0:Fin 2) c1 cost cut.hit cut.first
  refine ⟨allCut,?_,?_,?_,?_,?_⟩
  · rw [finalOut,done]
    exact endPose.1
  · rw [finalOut,done]
    exact endPose.2
  · intro i hi
    rw [finalOut,done]
    change D.lowB (e.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧ _
    unfold e
    rw [endQ]
    change D.lowB (Y.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧ _
    rw [←dB]
    exact yChart i hi
  · intro t ht z
    by_cases old : t≤cost
    · have eq : R t=phaseSpliceOldCfg 2 (Q t):=tie2.1 t old
      rw [eq]
      exact Qfields t old z
    · have last : t=paid:=by dsimp only [paid,cost] at *; omega
      rw [last]
      change C.keptB (out.tapeA z)=C.keptB (c.tapeA z) ∧ D.keptB (out.tapeB z)=D.keptB (c.tapeB z)
      rw [finalOut,done]
      exact Qfields cost (Nat.le_refl _) z
  · dsimp only [paid,rulerDoubleCost]
    omega

end TwoTapes.Physical.Preparation
