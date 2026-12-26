module

public import WindowTexPhysicalParentExponentDonorCopyToA

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed widened A alphabet. The old controller changes only its
old A payload, leaving the new parent exponent field untouched. -/
def texExponentAOldTable {q a b : Nat} (T : Table q a b) (ha : 0<a) :
    Table q (TexChildHeaderAlphabet a) b :=
  rulerSwapTable (texChildHeaderOldTable (rulerSwapTable T) ha)

def texExponentAOldProject {q a b : Nat} (ha : 0<a)
    (c : Configuration q (TexChildHeaderAlphabet a) b) : Configuration q a b :=
  rulerSwapCfg (packedBFieldProject ha
    (packedBFieldProject (texHeaderBasePositive a ha) (rulerSwapCfg c)))

def texExponentAOldSeed {q a b : Nat} (ha : 0<a) (c : Configuration q a b)
    (presence endpoints : Int → Fin 4) : Configuration q (TexChildHeaderAlphabet a) b :=
  ⟨c.state,fun z => unitRulerPack (texHeaderBasePositive a ha)
    (unitRulerPack ha (c.tapeA z) (endpoints z)) (presence z),c.tapeB,c.headA,c.headB⟩

theorem texExponentAOldSeedProjection {q a b : Nat} (ha : 0<a) (c : Configuration q a b)
    (presence endpoints : Int → Fin 4) :
    texExponentAOldProject ha (texExponentAOldSeed ha c presence endpoints)=c := by
  cases c with
  | mk state tapeA tapeB headA headB =>
    change (⟨state,(fun z => unitRulerOld ha (unitRulerOld (texHeaderBasePositive a ha)
      (unitRulerPack (texHeaderBasePositive a ha) (unitRulerPack ha (tapeA z) (endpoints z))
        (presence z)))),tapeB,headA,headB⟩ : Configuration q a b)=_
    have exactTape :
        (fun z => unitRulerOld ha (unitRulerOld (texHeaderBasePositive a ha)
          (unitRulerPack (texHeaderBasePositive a ha) (unitRulerPack ha (tapeA z) (endpoints z))
            (presence z))))=tapeA := by
      funext z
      rw [(unitRulerPackFields (texHeaderBasePositive a ha) _ _).1,(unitRulerPackFields ha _ _).1]
    rw [exactTape]

theorem texExponentAOldRunProjection {q a b : Nat} (T : Table q a b) (ha : 0<a)
    (c : Configuration q (TexChildHeaderAlphabet a) b) (t : Nat) :
    texExponentAOldProject ha (run (texExponentAOldTable T ha) c t)=run T (texExponentAOldProject ha c) t := by
  let u := rulerSwapCfg c
  let L := texChildHeaderOldTable (rulerSwapTable T) ha
  have twoSwap {s x y : Nat} (d : Configuration s x y) : rulerSwapCfg (rulerSwapCfg d)=d := rfl
  have first : run (texExponentAOldTable T ha) c t=rulerSwapCfg (run L u t) := rulerSwapRun L u t
  unfold texExponentAOldProject
  rw [first,twoSwap]
  change rulerSwapCfg (packedBFieldProject ha
    (packedBFieldProject (texHeaderBasePositive a ha) (run L u t)))=
    run T (rulerSwapCfg (packedBFieldProject ha (packedBFieldProject (texHeaderBasePositive a ha) u))) t
  have mid := texChildHeaderOldRunProjection (rulerSwapTable T) ha u t
  change packedBFieldProject ha (packedBFieldProject (texHeaderBasePositive a ha) (run L u t))=
    run (rulerSwapTable T) (packedBFieldProject ha (packedBFieldProject (texHeaderBasePositive a ha) u)) t at mid
  rw [mid]
  let y := packedBFieldProject ha (packedBFieldProject (texHeaderBasePositive a ha) u)
  have last : run (rulerSwapTable T) y t=rulerSwapCfg (run T (rulerSwapCfg y) t) :=
    rulerSwapRun T (rulerSwapCfg y) t
  change rulerSwapCfg (run (rulerSwapTable T) y t)=_
  rw [last,twoSwap]

end TwoTapes.Physical.Preparation
