module
public import WindowTexActualLateDirectBExteriorBelowWritesMaterial
public import WindowTexActualLatePositiveHeaderEightMaterial
public import WindowTexActualPreparedDepositReturnTenMaterial
public import WindowTexActualZeroSixBankDefinitionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The very same actual header-eight measured run has its entire B
visit path in the child header interval. Instantiate its existing
physical lease by the coordinate lower bound, not a new run or an
assumption on the earlier parent words. -/
theorem texActualLateHeaderEightPrefixBExteriorMaterial {a b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r) (low high:Fin a→Bool)
    (c:Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (e:Nat) (pos:0<e) (entry:c.state=0)
    (chart:∀ i<e,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (cutoff:Int) (below:cutoff≤c.headB) :
    let T:=texActualLatePositiveHeaderEightTableMaterial hb hr gr low high
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c)
    let paid:=e+(e+e)+e
    ∀ t≤paid,∀ z,z<cutoff → (run T seed t).tapeB z=c.tapeB z := by
  intro T seed paid
  have corridor (i:Nat) : cutoff≤c.headB+Int.ofNat i :=
    below.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le i)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visits⟩:=
    texActualLatePositiveHeaderEightMeasuredMaterial hb hr gr low high c e pos entry chart
      (fun _=>True) (fun z=>cutoff≤z) (fun _=>True) (fun _ _=>True.intro)
      (fun i _=>⟨corridor i,True.intro⟩) True.intro (fun i _=>corridor i)
  exact texActualLateDirectBExteriorBelowWritesMaterial T seed paid cutoff
    (fun t ht=>Or.inl ((visits t ht.le).2))

/-- The actual deposit and return10 stays in Bc..the actual record
through all paid prefixes. Its lower lease uses the original actual
anchor C-e=Bc, so every original parent B word below Bc is held. -/
theorem texActualLateDepositReturnTenPrefixBExteriorMaterial {p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (c:Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (Aj C Bc:Int) (a0:c.headA=Aj) (b0:c.headB=C)
    (m e:Nat) (pos:0<e) (anchor:C-Int.ofNat e=Bc)
    (slotLow firstExp lastExp:Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart:∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (endChart:∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0))
    (expChart:∀ i<e,let w:=c.tapeA (Aj+Int.ofNat i);firstExp w=decide (i=0) ∧ lastExp w=decide (i+1=e)) :
    let gr:=texEpochRecordGuidePos hg
    let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let body:=texOriginalDirectAViewTable view copy
    let put:=fun (w:Fin (TexEpochRecordGuideSize r)) (f:Bool)=>stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let deposit:=texOriginalDirectDepositLeftPlane gr body slotLow put
    let rewind:=texActualCompletedDepositReturnEightMaterial slotLow (texEpochRecordLeftRead hg) firstExp lastExp
    let startRewind:Fin 8:=phaseSpliceOldMode 4 (phaseSpliceOldMode 2 (0:Fin 2))
    let T:=phaseSpliceTable deposit rewind (1:Fin 2) startRewind
    let seed:=phaseSpliceOldCfg 8 c
    let n:=4*m+1
    let paid:=n+(n+n+(e+e))
    ∀ t≤paid,∀ z,z<Bc → (run T seed t).tapeB z=c.tapeB z := by
  intro gr view copy body put deposit rewind startRewind T seed n paid
  have dep (i:Nat):Bc≤C+Int.ofNat i := by
    have e0:0≤Int.ofNat e:=Int.natCast_nonneg e
    have i0:0≤Int.ofNat i:=Int.natCast_nonneg i
    omega
  have back (i:Nat)(hi:i≤e):Bc≤C-Int.ofNat i := by
    have cast: Int.ofNat i≤Int.ofNat e:=Int.ofNat_le.mpr hi
    omega
  obtain ⟨_,_,_,_,_,_,_,visits⟩:=
    texActualPreparedDepositReturnTenMaterial hp hd hh hr hg c entry Aj C Bc a0 b0 m e pos anchor slotLow firstExp lastExp
      lowChart endChart expChart (fun _=>True) (fun z=>Bc≤z) (fun _=>True)
      (fun _ _=>True.intro) (fun i _=>⟨dep i,True.intro⟩) (fun _ _=>True.intro) back
  exact texActualLateDirectBExteriorBelowWritesMaterial T seed paid Bc
    (fun t ht=>Or.inl ((visits t ht.le).2))

/-- The true six-state zero child bank starts at Bc, writing only
the five record columns and the zero-token cell. Its measured B
lower lease holds the original parent words on every paid prefix. -/
theorem texActualLateZeroSixPrefixBExteriorMaterial {p h b r:Nat}
    (hp:0<p) (h0:0<h) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (c:Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (Aj Bc:Int) (a0:c.headA=Aj) (b0:c.headB=Bc)
    (slotLow:Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart:∀ i≤4,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (endChart:∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0)) :
    let T:=texActualZeroSixBankMaterial hp hd hh hr hg slotLow
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    ∀ t≤11,∀ z,z<Bc → (run T seed t).tapeB z=c.tapeB z := by
  intro T seed
  have dep (i:Nat):Bc≤Bc+Int.ofNat i :=
    Int.le_add_of_nonneg_right (Int.natCast_nonneg i)
  obtain ⟨_,_,_,_,_,_,_,_,visits,_⟩:=
    texActualZeroDepositRewindClearWholeRecordMaterial hp h0 hd hh hr hg c entry Aj Bc a0 b0 slotLow lowChart endChart
      (fun _=>True) (fun z=>Bc≤z) (fun _=>True) (fun _=>True)
      (fun _ _=>True.intro) (fun i _=>⟨dep i,True.intro⟩) True.intro
  exact texActualLateDirectBExteriorBelowWritesMaterial T seed 11 Bc (fun t ht=>Or.inl ((visits t ht.le).2))

end TwoTapes.Physical.Preparation
