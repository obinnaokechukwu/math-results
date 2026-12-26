module
public import WindowTexActualEndpointStrictReceiptNonrootExteriorHeaderTreeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual strict child and its two genuine caller ticks remain
inside the parent's leased rectangle, preserve the original parent
header (strictly outside the child) and permanent A, and cannot be
the parent returned configuration at the distinct Bp.  The actual
paid child rectangle and actual caller rows are those exported by
the selected strict receipt, not assumed future observations. -/
theorem texActualStrictChildThroughCallerParentFenceMaterial
    {q u v a b k g : Nat} {OA : Type}
    (S : Table q a b) (zero returned peek resume : Fin q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (token first last : Fin b→Bool) (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (parentA parentB Aj Bc : Int) (K SB L m s paid : Nat)
    (child finish : Configuration q a b)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (origin : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB : Int→Prop)
    (insideA : parentA≤Aj ∧ Aj+Int.ofNat (K*m)≤parentA+Int.ofNat (K*L))
    (insideB : parentB<Bc-1 ∧ Bc+Int.ofNat (SB*m)≤parentB+Int.ofNat (SB*L))
    (headerBelow : ∀ i<s,parentB+Int.ofNat i<Bc) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch
    let R:=run S finish
    let W:=fun x:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    Work paid start=some (W finish,rows) →
    R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ →
    R 2=⟨resume,finish.tapeA,finish.tapeB,Aj,Bc⟩ →
    (∀ d≤2,Work (paid+d) start=some (W (R d),rows++texTwoTapeOriginalQuietReports R cur ord 0 d)) →
    (∀ t≤paid+2,∀ z rs,Work t start=some (z,rs)→ ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    (∀ t≤paid,∀ z rs,Work t start=some (z,rs)→
      Aj≤z.work.header.heads 0∧z.work.header.heads 0<Aj+Int.ofNat (K*m)∧
      Bc≤z.work.header.heads 1∧z.work.header.heads 1<Bc+Int.ofNat (SB*m)) →
    (∀ t≤paid,∀ z rs,Work t start=some (z,rs)→
      (∀ j,j<Bc∨Bc+Int.ofNat (SB*m)≤j→z.work.tape (1,j)=start.work.tape (1,j)) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))) →
    (∀ i<s,headerObserve (start.work.tape (1,parentB+Int.ofNat i))=headerObserve (origin.work.tape (1,parentB+Int.ofNat i))) →
    (∀ j,permanentA (start.work.tape (0,j))=permanentA (origin.work.tape (0,j))) →
    ∀ t≤paid+2,∀ z rs,Work t start=some (z,rs)→
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) ∧
        parentA≤z.work.header.heads 0∧z.work.header.heads 0<parentA+Int.ofNat (K*L)∧
        parentB≤z.work.header.heads 1∧z.work.header.heads 1<parentB+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,parentB+Int.ofNat i))=headerObserve (origin.work.tape (1,parentB+Int.ofNat i))) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j))) ∧
      ¬TexActualWrappedFrameAtReturned returned parentA parentB z := by
  intro P start R W Work headerObserve childEnd one two joined allOwn rectangle heldPrefix enteredHeader enteredPermanent
  have finishRect:=rectangle paid le_rfl (W finish) rows childEnd
  change Aj≤finish.headA ∧ finish.headA<Aj+Int.ofNat (K*m)∧Bc≤finish.headB∧finish.headB<Bc+Int.ofNat (SB*m) at finishRect
  have finishHeld:=heldPrefix paid le_rfl (W finish) rows childEnd
  intro t ht z rs actual
  have owned:=allOwn t ht z rs actual
  have geom : Aj≤z.work.header.heads 0 ∧ z.work.header.heads 0<Aj+Int.ofNat (K*m) ∧
      Bc-1≤z.work.header.heads 1 ∧ z.work.header.heads 1<Bc+Int.ofNat (SB*m) := by
    by_cases within : t≤paid
    · have h:=rectangle t within z rs actual
      exact ⟨h.1,h.2.1,by omega,h.2.2.2⟩
    · let d:=t-paid
      have dPos : 0<d := by dsimp [d]; omega
      have dCap : d≤2 := by dsimp [d]; omega
      have date : paid+d=t := by dsimp [d]; omega
      have reached:=joined d dCap
      rw [date] at reached
      have same : W (R d)=z := congrArg Prod.fst (Option.some.inj (reached.symm.trans actual))
      rw [←same]
      have cases : d=1∨d=2 := by omega
      rcases cases with firstTick|secondTick
      · rw [firstTick,one]
        change Aj≤Aj ∧ Aj<Aj+Int.ofNat (K*m) ∧ Bc-1≤Bc-1 ∧ Bc-1<Bc+Int.ofNat (SB*m)
        omega
      · rw [secondTick,two]
        change Aj≤Aj ∧ Aj<Aj+Int.ofNat (K*m) ∧ Bc-1≤Bc ∧ Bc<Bc+Int.ofNat (SB*m)
        omega
  have held : (∀ j,j<Bc∨Bc+Int.ofNat (SB*m)≤j→z.work.tape (1,j)=start.work.tape (1,j)) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j))) := by
    by_cases within : t≤paid
    · exact heldPrefix t within z rs actual
    · let d:=t-paid
      have dPos : 0<d := by dsimp [d]; omega
      have dCap : d≤2 := by dsimp [d]; omega
      have date : paid+d=t := by dsimp [d]; omega
      have reached:=joined d dCap
      rw [date] at reached
      have same : W (R d)=z := congrArg Prod.fst (Option.some.inj (reached.symm.trans actual))
      rw [←same]
      have cases : d=1∨d=2 := by omega
      rcases cases with firstTick|secondTick
      · rw [firstTick,one]
        exact finishHeld
      · rw [secondTick,two]
        exact finishHeld
  refine ⟨⟨owned,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact insideA.1.trans geom.1
  · exact geom.2.1.trans_le insideA.2
  · omega
  · exact geom.2.2.2.trans_le insideB.2
  · intro i hi
    exact (congrArg headerObserve (held.1 _ (Or.inl (headerBelow i hi)))).trans (enteredHeader i hi)
  · intro j
    exact (held.2 j).trans (enteredPermanent j)
  · intro h
    have hb:=h.2.2
    omega

end TwoTapes.Physical.Preparation
