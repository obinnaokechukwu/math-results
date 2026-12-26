module
public import WindowTexActualEpochRootRecordEndReverseAuthorMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Section 6's actual epoch loader has completed its final
increasing-coordinate synchronous load to the right end of the
stationary radius-2L record. Its fresh independent first-column
guide is the only stop read by this root author. The author
physically writes exactly 4L+1 tag bits and returns B to the first
record column, with A parked. This is a genuine new local opening
bank, not an assertion that the still-to-be-mounted root loader
already wrote this tag or that the initial I1 implies it. -/
theorem texActualEpochRootLoadedRecordEndAuthorMaterial {a p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (c : Configuration 3 a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b))
    (D0 : Int) (L : Nat) (positive : 0<L) (entry : c.state=0)
    (right : c.headB=D0+Int.ofNat (4*L))
    (leftGuide : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (D0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L,ownsB (D0+Int.ofNat i) ∧ writesB (D0+Int.ofNat i)) :
    let T:=texActualEpochRootRecordEndReverseTableMaterial hp hd hh hr hg
    let paid:=4*L+1
    let R:=run T c
    let out:=R paid
    let read:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let keep:=texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg
    paid≤5*L ∧ (∀ t<paid,(R t).state≠2) ∧ out.state=2 ∧
    out.headA=c.headA ∧ out.headB=D0 ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeB z)=keep (c.tapeB z) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ i≤4*L,read (out.tapeB (D0+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
    (∀ t≤paid,∀ z,z<D0 ∨ D0+Int.ofNat (4*L)<z → (R t).tapeB z=c.tapeB z) ∧
    ∀ t≤paid,∀ z,¬writesB z → (R t).tapeB z=c.tapeB z := by
  intro T paid R out read keep
  have epochSpan : 0<4*L :=Nat.mul_pos (by decide) positive
  have addr (i : Nat) (hi : i≤4*L) : c.headB-Int.ofNat i=D0+Int.ofNat (4*L-i) := by
    have cast : Int.ofNat (4*L-i)=Int.ofNat (4*L)-Int.ofNat i :=Int.ofNat_sub hi
    rw [right,cast,Int.add_sub_assoc]
  have chart (i : Nat) (hi : i≤4*L) : texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=4*L) := by
    rw [addr i hi,leftGuide _ (Nat.sub_le _ _)]
    by_cases last:i=4*L
    · simp [last]
    · have nonzero : 4*L-i≠0 :=by omega
      simp [last,nonzero]
  have grant (i : Nat) (hi : i≤4*L) : ownsB (c.headB-Int.ofNat i)∧writesB (c.headB-Int.ofNat i) :=by
    rw [addr i hi]
    exact lease _ (Nat.sub_le _ _)
  obtain ⟨early,done,a,b,visits,held,ends,outside,writable⟩:=
    texActualEpochRootRecordEndReverseMeasuredMaterial hp hd hh hr hg c (4*L) epochSpan entry chart ownsA ownsB writesB park grant
  have finalB : out.headB=D0 :=by
    rw [b,addr (4*L) le_rfl,Nat.sub_self]
    simp
  refine ⟨?_,early,done,a,finalB,visits,held,?_,?_,writable⟩
  · change 4*L+1≤5*L
    omega
  · intro i hi
    let j:=4*L-i
    have jCap : j≤4*L :=Nat.sub_le _ _
    have ix : 4*L-j=i :=by dsimp [j]; omega
    have e:=ends j jCap
    rw [addr j jCap,ix] at e
    by_cases last:i=4*L
    · have zero : j=0 :=by dsimp [j]; omega
      have observed : read (out.tapeB (D0+Int.ofNat i))=(if j=0 then (1:Fin 2) else 0) :=e
      rw [ite_eq_left zero] at observed
      rw [ite_eq_left last]
      exact observed
    · have nonzero : j≠0 :=by dsimp [j]; omega
      simpa only [ite_eq_right nonzero,ite_eq_right last] using e
  · intro t ht z off
    apply outside t ht z
    intro i hi eq
    have cap : i≤4*L :=by dsimp [paid] at ht; omega
    rw [addr i cap] at eq
    have delta : 4*L-i≤4*L :=Nat.sub_le _ _
    simp only [Int.ofNat_eq_natCast] at eq off
    omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Append this actual selected RecordEnd author to the genuine
attained final-load bank. The native phase-splice executes the first
new write on the existing producing gate: the total is literally
oldPaid+4L+1, not a separately invented launch or a second load.
The actual earlier loader must establish its own measured cut,
right head and independently fresh first-column guide. The result
is the same full spliced raw run, exact final end chart, original
loaded data and all owned head visits. -/
theorem texActualEpochRootLoadedRecordEndSpliceMaterial {q a p b g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<g)
    (old : Table q a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b))
    (c : Configuration q a (TexEpochRecordGuideSize g*TexOriginalSharedFrameB p b))
    (oldPaid : Nat) (gate : Fin q) (D0 : Int) (L : Nat) (positive : 0<L)
    (ownsA ownsB writesB : Int→Prop)
    (oldCut : TexEpochMeasuredBankCut old c oldPaid gate ownsA ownsB) :
    let reached:=run old c oldPaid
    let seed:=phaseSpliceView (0:Fin 3) reached
    let author:=texActualEpochRootRecordEndReverseTableMaterial (a:=a) hp hd hh hr hg
    let localPaid:=4*L+1
    let T:=phaseSpliceTable old author gate 0
    let globalSeed:=phaseSpliceOldCfg 3 c
    let out:=run T globalSeed (oldPaid+localPaid)
    let read:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let keep:=texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg
    reached.headB=D0+Int.ofNat (4*L) →
    (∀ i≤4*L,texEpochRecordLeftRead hg (reached.tapeB (D0+Int.ofNat i))=decide (i=0)) →
    (∀ i≤4*L,ownsB (D0+Int.ofNat i) ∧ writesB (D0+Int.ofNat i)) →
    localPaid≤5*L ∧
    TexEpochMeasuredBankCut T globalSeed (oldPaid+localPaid) (phaseSpliceNewMode q (2:Fin 3)) ownsA ownsB ∧
    out=phaseSpliceNewCfg q (run author seed localPaid) ∧
    out.headA=reached.headA ∧ out.headB=D0 ∧ out.tapeA=reached.tapeA ∧
    (∀ z,keep (out.tapeB z)=keep (reached.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (reached.tapeB z)) ∧
    (∀ i≤4*L,read (out.tapeB (D0+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) ∧
    (∀ z,z<D0 ∨ D0+Int.ofNat (4*L)<z → out.tapeB z=reached.tapeB z) ∧
    ∀ z,¬writesB z → out.tapeB z=reached.tapeB z := by
  intro reached seed author localPaid T globalSeed out read keep right guide lease
  have park : ownsA seed.headA :=(oldCut.visited oldPaid le_rfl).1
  obtain ⟨bound,first,hit,headA,headB,visits,held,ends,exterior,writable⟩:=
    texActualEpochRootLoadedRecordEndAuthorMaterial hp hd hh hr hg seed D0 L positive rfl right guide ownsA ownsB writesB park lease
  have newCut : TexEpochMeasuredBankCut author seed localPaid (2:Fin 3) ownsA ownsB :=
    ⟨first,hit,fun t ht=>(visits t ht).2⟩
  have paidPos : 0<localPaid :=Nat.succ_pos (4*L)
  obtain ⟨joined,final⟩:=texEpochMeasuredBankAppend old author c oldPaid localPaid gate (0:Fin 3) (2:Fin 3)
    ownsA ownsB oldCut newCut paidPos
  have finalEq : out=phaseSpliceNewCfg q (run author seed localPaid) :=final
  refine ⟨bound,joined,finalEq,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finalEq]
    exact headA
  · rw [finalEq]
    exact headB
  · rw [finalEq]
    exact (visits localPaid le_rfl).1
  · rw [finalEq]
    exact held localPaid le_rfl
  · rw [finalEq]
    exact ends
  · rw [finalEq]
    exact exterior localPaid le_rfl
  · rw [finalEq]
    exact writable localPaid le_rfl

end TwoTapes.Physical.Preparation
