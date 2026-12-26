module
public import WindowTexActualRootBoundedAClearMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal forty-mode bounded guide clearing table, fixed
independently of the actual epoch length. -/
def texActualRootBoundedAClearTableMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) : Table 40 a b :=
  let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,true]
  let H:=texActualRootAWriteFoldBankMaterial low high put 3
  let V:=phaseSpliceTable H.table (texActualRootAStationaryWriterTableMaterial (b:=b) put) H.stop 0
  let Q:=phaseSpliceTable F.table V F.stop 0
  let J:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,false,false]
  phaseSpliceTable Q J.table (phaseSpliceNewMode F.count (phaseSpliceNewMode H.count 1)) (0:Fin 14)

theorem texActualRootBoundedAClearNamedMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootBoundedAClearTableMaterial low high put
    let seed:=phaseSpliceView (0:Fin 40) c
    let paid:=4*N+(6*N+1)+6*N
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 39 ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=texActualRootAWritePrefixMaterial put c.tapeA ((-3:Int)*Int.ofNat N) (6*N+1) ∧
    paid=16*N+1 :=by
  intro T seed paid out
  let F:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,true]
  let H:=texActualRootAWriteFoldBankMaterial low high put 3
  let J:=texActualRootLeftMeterFoldBankMaterial (a:=a) low high [false,false,false]
  have eq : phaseSpliceOldCfg J.count (phaseSpliceOldCfg (H.count+2) (F.enter c))=seed:=by
    change (⟨phaseSpliceOldMode 14 (phaseSpliceOldMode 16
        (phaseSpliceOldMode 4 (phaseSpliceOldMode 4 c.state))),c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 40 a b)=_
    rw [entry]; rfl
  let realSeed:=phaseSpliceOldCfg J.count (phaseSpliceOldCfg (H.count+2) (F.enter c))
  have h : TexEpochMeasuredBankCut T realSeed paid 39 ownsA ownsB ∧
      (run T realSeed paid).headA=(-3:Int)*Int.ofNat N ∧ (run T realSeed paid).headB=c.headB ∧
      (run T realSeed paid).tapeB=c.tapeB ∧ (run T realSeed paid).tapeA=texActualRootAWritePrefixMaterial put c.tapeA ((-3:Int)*Int.ofNat N) (6*N+1) ∧ paid=16*N+1 :=
    texActualRootBoundedAClearMaterial low high put c N positive entry origin chart ownsA ownsB writesA grantA grantB
  have seedEq : realSeed=seed:=eq
  rw [seedEq] at h
  exact h

end TwoTapes.Physical.Preparation
