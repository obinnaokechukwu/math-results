module
public import WindowTexActualDonorCopyReanchorVisitsMaterial
public import WindowTexActualDonorFirstTerminalMaterial
public import WindowUnaryRulerAlternation
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original positive header block is the literal A/B conjugate
of the six-state measured donor copy and dual reanchor. No launch tick
or new physical work is added. -/
def texActualPositiveHeaderSixMaterial {a b : Nat} (hb : 0<b) (low high : Fin a→Bool) :
    Table 6 a (TexChildHeaderAlphabet b) :=
  let H:=texChildHeaderPackedWriter hb
  rulerSwapTable (phaseSpliceTable (texExponentDonorCopyToA hb low high)
    (unaryShortTwoRewindTable H.first low) (1:Fin 2) (0:Fin 4))

theorem texActualPositiveHeaderSixMeasuredMaterial {a b : Nat}
    (hb : 0<b) (low high : Fin a→Bool)
    (c : Configuration 2 a (TexChildHeaderAlphabet b)) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e, low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (ownsA ownsB writeHeader : Int→Prop)
    (readA : ∀ i<e,ownsA (c.headA+Int.ofNat i))
    (writeB : ∀ i<e,ownsB (c.headB+Int.ofNat i) ∧ writeHeader (c.headB+Int.ofNat i)) :
    let H:=texChildHeaderPackedWriter hb
    let T:=texActualPositiveHeaderSixMaterial hb low high
    let R:=run T (phaseSpliceOldCfg 4 c)
    let final:=R (e+(e+e))
    (∀ t<e+(e+e),(R t).state≠5) ∧ final.state=5 ∧
    final.headA=c.headA ∧ final.headB=c.headB ∧ final.tapeA=c.tapeA ∧
    (∀ z,texHeaderBody hb (final.tapeB z)=texHeaderBody hb (c.tapeB z)) ∧
    (∀ z,(∀ i<e,z≠c.headB+Int.ofNat i)→final.tapeB z=c.tapeB z) ∧
    (∀ i<e,let w:=final.tapeB (c.headB+Int.ofNat i)
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    ∀ t≤e+(e+e),ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro H T R final
  let raw:=rulerSwapCfg c
  let old:=phaseSpliceTable (texExponentDonorCopyToA hb low high)
    (unaryShortTwoRewindTable H.first low) (1:Fin 2) (0:Fin 4)
  let U:=run old (phaseSpliceOldCfg 4 raw)
  have modes : raw.state=0 := entry
  have chartRaw (i : Nat) (hi : i<e) :
      let w:=raw.tapeB (raw.headB+Int.ofNat i)
      (fun (_ : Fin a)=>true) w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e) :=
    ⟨rfl,(chart i hi).1,(chart i hi).2⟩
  obtain ⟨mode,headB,headA,tapeA,body,exterior,marks⟩ :=
    texExponentDonorCopyAndReanchor hb (fun _=>true) low high raw e pos modes chartRaw
      ownsB ownsA writeHeader readA writeB
  obtain ⟨early,_⟩ := texExponentDonorFirstTerminal hb (fun _=>true) low high raw e pos modes chartRaw
      ownsB ownsA writeHeader readA writeB
  have visits := texActualDonorCopyReanchorVisitsMaterial hb (fun _=>true) low high raw e pos modes chartRaw
      ownsB ownsA writeHeader readA writeB
  have same (t : Nat) : R t=rulerSwapCfg (U t) :=
    rulerSwapRun old (phaseSpliceOldCfg 4 raw) t
  have endEq : final=rulerSwapCfg (U (e+(e+e))) := same _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [same t]
    exact early t ht
  · rw [endEq]; exact mode
  · rw [endEq]; exact headA
  · rw [endEq]; exact headB
  · rw [endEq]; exact tapeA
  · intro z; rw [endEq]; exact body z
  · intro z hz; rw [endEq]; exact exterior z hz
  · intro i hi; rw [endEq]; exact marks i hi
  · intro t ht
    rw [same t]
    exact ⟨(visits t ht).2,(visits t ht).1⟩

end TwoTapes.Physical.Preparation
