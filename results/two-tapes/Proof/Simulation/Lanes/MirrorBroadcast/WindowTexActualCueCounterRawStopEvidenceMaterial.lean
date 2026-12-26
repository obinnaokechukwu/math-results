module
public import WindowTexCounterActualArbitrarySlotDecision

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Counter evidence belongs to the exact attained cue tape and
the unique observed original first allocator stop. No future
moving execution is supplied. -/
def TexActualCueCounterRawStopEvidenceMaterial {n a b raw : Nat}
    (F : TexSlotCounterLens b raw) (T : Table n a b) (seed : Configuration n a b) (stop : Fin n)
    (ALo : Int) (u : Nat) (cue : Int→Fin b) : Prop :=
  ∃ time : Nat,
    (∀ t<time,(run T seed t).state≠stop) ∧ (run T seed time).state=stop ∧
    ∀ i<u,let z:=ALo+Int.ofNat i
      F.digit (cue z)=F.digit ((run T seed time).tapeB z) ∧
      F.lo (cue z)=F.lo ((run T seed time).tapeB z) ∧
      F.hi (cue z)=F.hi ((run T seed time).tapeB z)

/-- Genuine observed-stop chart transfers without a second
execution or a newly chosen physical tape. -/
theorem texActualCueCounterChartOfRawStopEvidenceMaterial {n a b raw : Nat}
    (F : TexSlotCounterLens b raw) (T : Table n a b) (seed : Configuration n a b) (stop : Fin n)
    (ALo : Int) (u : Nat) (cue : Int→Fin b)
    (observed : ∀ time : Nat,(∀ t<time,(run T seed t).state≠stop) → (run T seed time).state=stop →
      (∀ i<u,let w:=(run T seed time).tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit ((run T seed time).tapeB (ALo+Int.ofNat i)))=0)
    (evidence : TexActualCueCounterRawStopEvidenceMaterial F T seed stop ALo u cue) :
    (∀ i<u,let w:=cue (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (cue (ALo+Int.ofNat i)))=0 :=by
  obtain ⟨time,earlier,hit,held⟩:=evidence
  obtain ⟨marks,zero⟩:=observed time earlier hit
  refine ⟨?_,?_⟩
  · intro i hi
    exact ⟨(held i hi).2.1.trans (marks i hi).1,(held i hi).2.2.trans (marks i hi).2⟩
  · rw [←zero]
    exact texSlotCounterValueCongr u _ _ (fun i hi=>(held i hi).1)

end TwoTapes.Physical.Preparation
