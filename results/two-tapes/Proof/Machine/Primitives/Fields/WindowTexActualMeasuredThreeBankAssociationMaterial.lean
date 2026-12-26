module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Three measured actual local banks with the original
right-associated literal state layout. Each measured next bank
starts on exactly the previously attained physical tape and
heads, only finite launch view changes. -/
theorem texActualMeasuredThreeBankRightMaterial {n m l a b : Nat}
    (A : Table n a b) (B : Table m a b) (C : Table l a b)
    (c : Configuration n a b) (p q r : Nat)
    (gA : Fin n) (launchB gB : Fin m) (launchC gC : Fin l)
    (ownsA ownsB : Int→Prop)
    (first : TexEpochMeasuredBankCut A c p gA ownsA ownsB)
    (second : TexEpochMeasuredBankCut B (phaseSpliceView launchB (run A c p)) q gB ownsA ownsB)
    (third : TexEpochMeasuredBankCut C
      (phaseSpliceView launchC (run B (phaseSpliceView launchB (run A c p)) q)) r gC ownsA ownsB)
    (qp : 0<q) (rp : 0<r) :
    let BC:=phaseSpliceTable B C gB launchC
    let T:=phaseSpliceTable A BC gA (phaseSpliceOldMode l launchB)
    let seed:=phaseSpliceOldCfg (m+l) c
    let endC:=run C (phaseSpliceView launchC (run B (phaseSpliceView launchB (run A c p)) q)) r
    TexEpochMeasuredBankCut T seed (p+(q+r)) (phaseSpliceNewMode n (phaseSpliceNewMode m gC)) ownsA ownsB ∧
    run T seed (p+(q+r))=phaseSpliceNewCfg n (phaseSpliceNewCfg m endC) := by
  intro BC T seed endC
  let u:=run A c p
  let bseed:=phaseSpliceView launchB u
  obtain ⟨bcCut,bcEnd⟩:=texEpochMeasuredBankAppend B C bseed q r gB launchC gC ownsA ownsB second third rp
  have same : phaseSpliceOldCfg l bseed=phaseSpliceView (phaseSpliceOldMode l launchB) u := rfl
  have next : TexEpochMeasuredBankCut BC (phaseSpliceView (phaseSpliceOldMode l launchB) u)
      (q+r) (phaseSpliceNewMode m gC) ownsA ownsB := by rw [←same]; exact bcCut
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend A BC c p (q+r) gA (phaseSpliceOldMode l launchB)
    (phaseSpliceNewMode m gC) ownsA ownsB first next (by omega)
  refine ⟨whole,?_⟩
  rw [finish,←same,bcEnd]

/-- Same exact measured physical composition in the original
left-associated literal state layout. The independent state
embedding is preserved rather than equating the two tables. -/
theorem texActualMeasuredThreeBankLeftMaterial {n m l a b : Nat}
    (A : Table n a b) (B : Table m a b) (C : Table l a b)
    (c : Configuration n a b) (p q r : Nat)
    (gA : Fin n) (launchB gB : Fin m) (launchC gC : Fin l)
    (ownsA ownsB : Int→Prop)
    (first : TexEpochMeasuredBankCut A c p gA ownsA ownsB)
    (second : TexEpochMeasuredBankCut B (phaseSpliceView launchB (run A c p)) q gB ownsA ownsB)
    (third : TexEpochMeasuredBankCut C
      (phaseSpliceView launchC (run B (phaseSpliceView launchB (run A c p)) q)) r gC ownsA ownsB)
    (qp : 0<q) (rp : 0<r) :
    let AB:=phaseSpliceTable A B gA launchB
    let T:=phaseSpliceTable AB C (phaseSpliceNewMode n gB) launchC
    let seed:=phaseSpliceOldCfg l (phaseSpliceOldCfg m c)
    let endC:=run C (phaseSpliceView launchC (run B (phaseSpliceView launchB (run A c p)) q)) r
    TexEpochMeasuredBankCut T seed ((p+q)+r) (phaseSpliceNewMode (n+m) gC) ownsA ownsB ∧
    run T seed ((p+q)+r)=phaseSpliceNewCfg (n+m) endC := by
  intro AB T seed endC
  let v:=run B (phaseSpliceView launchB (run A c p)) q
  let abSeed:=phaseSpliceOldCfg m c
  let abOut:=run AB abSeed (p+q)
  obtain ⟨abCut,abEnd⟩:=texEpochMeasuredBankAppend A B c p q gA launchB gB ownsA ownsB first second qp
  have ax : abOut=phaseSpliceNewCfg n v := abEnd
  have same : phaseSpliceView launchC abOut=phaseSpliceView launchC v := by rw [ax]; rfl
  have next : TexEpochMeasuredBankCut C (phaseSpliceView launchC abOut) r gC ownsA ownsB := by rw [same]; exact third
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend AB C abSeed (p+q) r (phaseSpliceNewMode n gB) launchC gC
    ownsA ownsB abCut next rp
  refine ⟨whole,?_⟩
  rw [finish,same]

end TwoTapes.Physical.Preparation
