module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual paid splice and both projected field observations, with no
new launch tick. The two genuine local measured cuts and observations
are the only hypotheses; the composed trace is derived. -/
theorem texActualRootMeasuredAppendObserversMaterial
    {n m a b : Nat} {α β : Type}
    (U : Table n a b) (V : Table m a b) (c : Configuration n a b)
    (p q : Nat) (gate : Fin n) (launch stop : Fin m)
    (ownsA ownsB : Int → Prop)
    (first : TexEpochMeasuredBankCut U c p gate ownsA ownsB)
    (second : TexEpochMeasuredBankCut V (phaseSpliceView launch (run U c p)) q stop ownsA ownsB)
    (positive : 0<q) (Aobs : Fin a → α) (Bobs : Fin b → β)
    (oldObs : ∀ t≤p,∀ z,
      Aobs ((run U c t).tapeA z)=Aobs (c.tapeA z) ∧
      Bobs ((run U c t).tapeB z)=Bobs (c.tapeB z))
    (newObs : ∀ t≤q,∀ z,
      Aobs ((run V (phaseSpliceView launch (run U c p)) t).tapeA z)=Aobs (c.tapeA z) ∧
      Bobs ((run V (phaseSpliceView launch (run U c p)) t).tapeB z)=Bobs (c.tapeB z)) :
    let T:=phaseSpliceTable U V gate launch
    let seed:=phaseSpliceOldCfg m c
    let R:=run T seed
    TexEpochMeasuredBankCut T seed (p+q) (phaseSpliceNewMode n stop) ownsA ownsB ∧
    R (p+q)=phaseSpliceNewCfg n (run V (phaseSpliceView launch (run U c p)) q) ∧
    (∀ t≤p+q,∀ z,Aobs ((R t).tapeA z)=Aobs (c.tapeA z) ∧ Bobs ((R t).tapeB z)=Bobs (c.tapeB z)) := by
  intro T seed R
  obtain ⟨cut,final⟩:=texEpochMeasuredBankAppend U V c p q gate launch stop ownsA ownsB first second positive
  have join:=runPhaseSpliceAtFirst U V gate launch c p first.hit first.first
  refine ⟨cut,final,?_⟩
  intro t ht z
  by_cases old : t≤p
  · have eq : R t=phaseSpliceOldCfg m (run U c t):=join.1 t old
    rw [eq]
    exact oldObs t old z
  · have cap : t-p-1+1≤q:=by omega
    have clock : p+(t-p-1+1)=t:=by omega
    have eq : R t=phaseSpliceNewCfg n (run V (phaseSpliceView launch (run U c p)) (t-p-1+1)):=by
      have h:=join.2 (t-p-1)
      rw [clock] at h
      exact h
    rw [eq]
    exact newObs _ cap z

end TwoTapes.Physical.Preparation
