module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualMovingPhysicalInputMaterial
public import WindowTexActualRetainedCapturesAndRewindsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected moving return reauthors the current tile from
its genuine physical Nav chart. Outside it, the strict child's
rectangle exterior and the measured repaint preserve raw A. This
transfers the same whole allocated low and original home observer,
without using any identity of old and new tables. -/
theorem texActualMovingReturnedHistoryCustodyMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(ordinary:Bool)(A1 W Bc B0 ALo:Int)(m u e j K L paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (referenceA:Int → Fin (2*TexSelectedAllocatorFullA p a))
    (x resumed out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (live:j<2^u) (positive:0<j) (km:0<K*m)
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode ordinary
      (A1+Int.ofNat (j*(K*m))) W Bc B0 ALo m u e j K paid center reverse used logicalOut x resumed out)
    (outside:∀z,z<A1+Int.ofNat (j*(K*m))∨A1+Int.ofNat (j*(K*m))+Int.ofNat (K*m)≤z → resumed.tapeA z=x.tapeA z)
    (referenceLow:∀i<2^u,∀t<K*m,rulerLowBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0))
    (lowHeld:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z))))
    (home:∀z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (x.tapeA z)=decide (z=A1))
    (beforeW:∀z,z<W → resumed.tapeB z=x.tapeB z) (Bw:W≤Bc):
    let Aj:=A1+Int.ofNat (j*(K*m))
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    (∀z,z<Aj∨Aj+Int.ofNat (K*m)≤z → out.tapeA z=x.tapeA z) ∧
    (∀z,rulerLowBit (unitRulerBits (nav (out.tapeA z)))=rulerLowBit (unitRulerBits (nav (referenceA z)))) ∧
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (out.tapeA z)=decide (z=A1)) ∧
    (∀z,z<W → out.tapeB z=x.tapeB z) :=by
  intro Aj nav
  have exterior (z:Int)(hz:z<Aj∨Aj+Int.ofNat (K*m)≤z):out.tapeA z=x.tapeA z:=by
    have off (i:Nat)(hi:i<K*m):z≠Aj+Int.ofNat i:=by
      have lower:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      have upper:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr hi
      omega
    exact (stage.exteriorA z off).trans (outside z hz)
  have tileCell (z:Int)(inside:Aj≤z∧z<Aj+Int.ofNat (K*m)):∃i<K*m,z=Aj+Int.ofNat i:=by
    let i:=(z-Aj).toNat
    have cast:Int.ofNat i=z-Aj:=Int.toNat_of_nonneg (by omega)
    have hi:i<K*m:=Int.ofNat_lt.mp (show Int.ofNat i<Int.ofNat (K*m) by rw [cast]; omega)
    exact ⟨i,hi,by rw [cast]; omega⟩
  refine ⟨exterior,?_,?_,?_⟩
  · intro z
    by_cases off:z<Aj∨Aj+Int.ofNat (K*m)≤z
    · rw [exterior z off]
      exact lowHeld z
    · have inside:Aj≤z∧z<Aj+Int.ofNat (K*m):=by omega
      obtain ⟨i,hi,cell⟩:=tileCell z inside
      rw [cell]
      have addr:A1+Int.ofNat (j*(K*m)+i)=Aj+Int.ofNat i:=by
        dsimp only [Aj]
        rw [show Int.ofNat (j*(K*m)+i)=Int.ofNat (j*(K*m))+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm,Int.add_assoc]
      have h:=referenceLow j live i hi
      rw [addr] at h
      exact (stage.nav i hi).1.trans h.symm
  · intro z lo hi
    by_cases off:z<Aj∨Aj+Int.ofNat (K*m)≤z
    · rw [exterior z off]
      exact home z lo hi
    · have inside:Aj≤z∧z<Aj+Int.ofNat (K*m):=by omega
      obtain ⟨i,ii,cell⟩:=tileCell z inside
      rw [cell]
      have p:0<j*(K*m):=Nat.mul_pos positive km
      have addpos:0<Int.ofNat (j*(K*m)):=Int.ofNat_lt.mpr p
      have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      have neq:Aj+Int.ofNat i≠A1:=by dsimp only [Aj]; omega
      rw [decide_eq_false neq]
      exact (stage.nav i ii).2.2.1
  · intro z hz
    exact (stage.off z ⟨hz.trans_le Bw,Or.inl hz⟩).trans (beforeW z hz)

end TwoTapes.Physical.Preparation
