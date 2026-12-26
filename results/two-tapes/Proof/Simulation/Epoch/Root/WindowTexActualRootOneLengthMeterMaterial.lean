module
public import WindowTexActualRootBDirectionalSweepMaterial
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One physical master-length displacement. A moves left on the
forward B-ruler stroke, including its producing tick; the genuine
return stroke keeps A parked. Both strokes are paid, B returns to
its original origin, and the exact A displacement is N. -/
def texActualRootOneLengthMeterTableMaterial {a b : Nat} (low high : Fin b→Bool) : Table 4 a b :=
  texActualRootSwapTableMaterial (signedRulerSweepPair low high .left .stay true false)

theorem texActualRootOneLengthMeterMeasuredMaterial {a b : Nat} (low high : Fin b→Bool)
    (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB : Int→Prop)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i))
    (grantA : ∀ i≤N,ownsA (c.headA-Int.ofNat i)) :
    let T:=texActualRootOneLengthMeterTableMaterial (a:=a) low high
    let seed:=phaseSpliceOldCfg 2 c
    let out:=run T seed (N+N)
    TexEpochMeasuredBankCut T seed (N+N) 3 ownsA ownsB ∧
    out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB ∧
    out.headA=c.headA-Int.ofNat N ∧ out.headB=c.headB := by
  intro T seed out
  let d:=texActualRootSwapCfgMaterial c
  let V:=signedRulerSweepPair low high (b:=a) .left .stay true false
  have de : d.state=0:=entry
  have preA (i : Nat) (hi : i≤N) : ownsA (signedRulerAddress d.headB .left i) :=by
    change ownsA (c.headA + (-1)*Int.ofNat i)
    rw [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
    exact grantA i hi
  have postA (i : Nat) (_hi : i≤N-1) : ownsA (signedRulerAddress (signedRulerAddress d.headB .left N) .stay i) :=by
    change ownsA (c.headA+(-1)*Int.ofNat N+0*Int.ofNat i)
    simp only [Int.neg_mul,Int.one_mul,Int.zero_mul,Int.add_zero,←Int.sub_eq_add_neg]
    exact grantA N (Nat.le_refl _)
  obtain ⟨early,last,visits⟩:=signedRulerSweepPairRun low high .left .stay true false d N positive de
    chart ownsB ownsA grantB preA postA
  have join (t : Nat) : texActualRootSwapCfgMaterial (run T seed t)=run V (phaseSpliceOldCfg 2 d) t :=
    texActualRootSwapRunMaterial V seed t
  have terminal :=(join (N+N)).trans last
  have pose : signedRulerAddress (signedRulerAddress d.headB .left N) .stay (N-1)=c.headA-Int.ofNat N :=by
    change c.headA+(-1)*Int.ofNat N+0*Int.ofNat (N-1)=_
    simp only [Int.neg_mul,Int.one_mul,Int.zero_mul,Int.add_zero,←Int.sub_eq_add_neg]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro t ht bad
    apply early t ht
    exact (congrArg (fun x=>x.state) (join t).symm).trans bad
  · exact congrArg (fun x=>x.state) terminal
  · intro t ht
    have meet:=visits t ht
    have atA:=congrArg (fun x=>x.headB) (join t)
    have atB:=congrArg (fun x=>x.headA) (join t)
    exact ⟨by change ownsA (texActualRootSwapCfgMaterial (run T seed t)).headB; rw [atA]; exact meet.2,
      by change ownsB (texActualRootSwapCfgMaterial (run T seed t)).headA; rw [atB]; exact meet.1⟩
  · exact congrArg (fun x=>x.tapeB) terminal
  · exact congrArg (fun x=>x.tapeA) terminal
  · exact (congrArg (fun x=>x.headB) terminal).trans pose
  · exact congrArg (fun x=>x.headA) terminal

end TwoTapes.Physical.Preparation
