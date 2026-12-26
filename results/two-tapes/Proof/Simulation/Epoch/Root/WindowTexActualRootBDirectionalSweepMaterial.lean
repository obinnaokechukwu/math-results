module
public import WindowUnarySignedRulerSweepPair
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact coordinate transposition of the physical two-tape
configuration and row. This is an actual fixed finite table,
not a runtime machine change. The B-driven ruler is the literal
transpose of the native A-driven two-stroke itinerary. -/
def texActualRootSwapCfgMaterial {n a b : Nat} (c : Configuration n a b) : Configuration n b a :=
  ⟨c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

def texActualRootSwapTableMaterial {n a b : Nat} (T : Table n b a) : Table n a b :=
  fun q x y=>let p:=T q y x; ⟨p.state,p.writeB,p.writeA,p.moveB,p.moveA⟩

theorem texActualRootSwapRunMaterial {n a b : Nat} (T : Table n b a) (c : Configuration n a b) (t : Nat) :
    texActualRootSwapCfgMaterial (run (texActualRootSwapTableMaterial T) c t)=
      run T (texActualRootSwapCfgMaterial c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change texActualRootSwapCfgMaterial (step (texActualRootSwapTableMaterial T)
      (run (texActualRootSwapTableMaterial T) c t))=step T (run T (texActualRootSwapCfgMaterial c) t)
    change step T (texActualRootSwapCfgMaterial (run (texActualRootSwapTableMaterial T) c t))=
      step T (run T (texActualRootSwapCfgMaterial c) t)
    exact congrArg (step T) ih

/-- B drives the two real alternating strokes of its ruler.
A pays one left move for EVERY row, including both producing
rows, so the exact displacement is 2N and B returns to its left
ruler origin. No A head marker is used as a counter. -/
def texActualRootRadiusMeterTableMaterial {a b : Nat} (low high : Fin b→Bool) : Table 4 a b :=
  texActualRootSwapTableMaterial (signedRulerSweepPair low high .left .left true true)

theorem texActualRootRadiusMeterMeasuredMaterial {a b : Nat} (low high : Fin b→Bool)
    (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB : Int→Prop)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i))
    (grantA : ∀ i≤N+N,ownsA (c.headA-Int.ofNat i)) :
    let T:=texActualRootRadiusMeterTableMaterial (a:=a) low high
    let seed:=phaseSpliceOldCfg 2 c
    let out:=run T seed (N+N)
    TexEpochMeasuredBankCut T seed (N+N) 3 ownsA ownsB ∧
    out.tapeA=c.tapeA ∧ out.tapeB=c.tapeB ∧
    out.headA=c.headA-Int.ofNat (N+N) ∧ out.headB=c.headB := by
  intro T seed out
  let d:=texActualRootSwapCfgMaterial c
  let V:=signedRulerSweepPair low high (b:=a) .left .left true true
  have de : d.state=0:=entry
  have preA (i : Nat) (hi : i≤N) : ownsA (signedRulerAddress d.headB .left i) :=by
    change ownsA (c.headA + (-1)*Int.ofNat i)
    rw [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
    exact grantA i (by omega)
  have postA (i : Nat) (hi : i≤N) : ownsA (signedRulerAddress (signedRulerAddress d.headB .left N) .left i) :=by
    change ownsA (c.headA+(-1)*Int.ofNat N+(-1)*Int.ofNat i)
    simp only [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
    have eq : c.headA-Int.ofNat N-Int.ofNat i=c.headA-Int.ofNat (N+i) :=by
      rw [show Int.ofNat (N+i)=Int.ofNat N+Int.ofNat i from Int.natCast_add _ _]
      omega
    rw [eq]
    exact grantA _ (by omega)
  obtain ⟨early,last,visits⟩:=signedRulerSweepPairRun low high .left .left true true d N positive de
    chart ownsB ownsA grantB preA postA
  have join (t : Nat) : texActualRootSwapCfgMaterial (run T seed t)=run V (phaseSpliceOldCfg 2 d) t :=
    texActualRootSwapRunMaterial V seed t
  have terminal :=(join (N+N)).trans last
  have pose : signedRulerAddress (signedRulerAddress d.headB .left N) .left N=c.headA-Int.ofNat (N+N) :=by
    change c.headA+(-1)*Int.ofNat N+(-1)*Int.ofNat N=c.headA-Int.ofNat (N+N)
    simp only [Int.neg_mul,Int.one_mul,←Int.sub_eq_add_neg]
    rw [show Int.ofNat (N+N)=Int.ofNat N+Int.ofNat N from Int.natCast_add _ _]
    omega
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
