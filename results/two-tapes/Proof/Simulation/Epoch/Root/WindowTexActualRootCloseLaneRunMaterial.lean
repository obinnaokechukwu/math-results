module
public import WindowTexActualRootSourceDrivenCopyRunMaterial
public import WindowTexActualRootBDirectionalSweepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual source-driven B-to-A three-state stationary
copyback. Its stopping bit is the original RecordEnd on
the immutable physical B record. -/
def texActualRootCloseLaneTableMaterial {a b : Nat} (high : Fin b→Bool) (put : Fin a→Fin b→Fin a) :
    Table 3 a b :=
  texActualRootSwapTableMaterial (texActualRootSourceDrivenCopyTableMaterial high put)

def texActualRootCloseLanePrefixMaterial {a b : Nat} (c : Configuration 3 a b)
    (put : Fin a→Fin b→Fin a) (i : Nat) : Int→Fin a :=
  texActualRootSourceDrivenLoadedPrefixMaterial (texActualRootSwapCfgMaterial c) put i

theorem texActualRootCloseLaneRunMaterial {a b : Nat}
    (high : Fin b→Bool) (put : Fin a→Fin b→Fin a) (c : Configuration 3 a b)
    (N : Nat) (entry : c.state=0)
    (endGuide : ∀ i≤4*N,high (c.tapeB (c.headB+Int.ofNat i))=decide (i=4*N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i≤4*N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootCloseLaneTableMaterial high put
    let R:=run T c
    let paid:=8*N+1
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 2 ownsA ownsB ∧
    out.headA=c.headA+Int.ofNat (4*N) ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    out.tapeA=texActualRootCloseLanePrefixMaterial c put (4*N+1) ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB) :=by
  intro T R paid out
  let d:=texActualRootSwapCfgMaterial c
  let V:=texActualRootSourceDrivenCopyTableMaterial high put
  obtain ⟨even,odd,early,done,visits,_writes⟩:=texActualRootSourceDrivenLoadRunMaterial N high put d entry endGuide
    ownsB ownsA writesA grantB (fun i hi=>(grantA i hi).1) (fun i hi=>(grantA i hi).2)
  have join (t : Nat) : texActualRootSwapCfgMaterial (R t)=run V d t:=texActualRootSwapRunMaterial V c t
  have terminal:=(join paid).trans done
  have finalA : out.headA=c.headA+Int.ofNat (4*N):=congrArg (fun q=>q.headB) terminal
  have finalB : out.headB=c.headB+Int.ofNat (4*N):=congrArg (fun q=>q.headA) terminal
  have finalTape : out.tapeA=texActualRootCloseLanePrefixMaterial c put (4*N+1):=congrArg (fun q=>q.tapeB) terminal
  refine ⟨⟨?_,congrArg (fun q=>q.state) terminal,?_⟩,finalA,finalB,finalTape,?_⟩
  · intro t ht wrong
    apply early t ht
    exact (congrArg (fun q=>q.state) (join t).symm).trans wrong
  · intro t ht
    by_cases eq : t=paid
    · subst t
      change ownsA out.headA ∧ ownsB out.headB
      rw [finalA,finalB]
      exact ⟨(grantA _ (Nat.le_refl _)).1,grantB _ (Nat.le_refl _)⟩
    · have small : t≤8*N:=by change t≤8*N+1 at ht; change t≠8*N+1 at eq; omega
      have f:=visits t small
      have ha:=congrArg (fun q=>q.headB) (join t)
      have hb:=congrArg (fun q=>q.headA) (join t)
      exact ⟨by change ownsA (texActualRootSwapCfgMaterial (R t)).headB; rw [ha]; exact f.2,
        by change ownsB (texActualRootSwapCfgMaterial (R t)).headA; rw [hb]; exact f.1⟩
  · intro t ht
    let i:=t/2
    have hi : i≤4*N:=by change t≤8*N+1 at ht; dsimp only [i]; omega
    have parity : t%2=0 ∨ t%2=1:=by omega
    rcases parity with evenTime|oddTime
    · have clock : t=2*i:=by dsimp only [i]; omega
      rw [clock]
      exact congrArg (fun q=>q.tapeA) ((join (2*i)).trans (even i hi))
    · have clock : t=2*i+1:=by dsimp only [i]; omega
      rw [clock]
      exact congrArg (fun q=>q.tapeA) ((join (2*i+1)).trans (odd i hi))

end TwoTapes.Physical.Preparation
