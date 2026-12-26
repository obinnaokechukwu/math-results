module
public import WindowTexRefinedActualFullBpPut
public import WindowTexActualSharedUnitRawSetterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real returning first child/reset remains outside the original
parent header and left Bp guide corridor. The actual original raw B
custody below Bc-1 carries the genuinely authored two-ended Bp chart
and independent token/first/last header chart to range six. The
cleaned temporary mirror is a distinct outer selector and never
substituted for the persistent inner Bp guide. -/
theorem texActualCleanParentHeaderAndBpGuideAfterResetMaterial {p b g k : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (Bparent Bc : Int) (s L m : Nat) (mp : 0<m)
    (layout : Bc=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m))
    (inlet returned : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let bpRead:=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
    let bp:=fun w=>decide (bpRead w=(1:Fin 2))
    let token:=texActualSharedUnitTokenMaterial hr gr
    let first:=fun w=>rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    let last:=fun w=>rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr w)))
    (∀ z,Bparent≤z → z≤Bc-1 → bpRead (inlet z)=(if z=Bparent ∨ z=Bc-1 then 1 else 0)) →
    (∀ i<s,let w:=inlet (Bparent+Int.ofNat i)
      token w=true ∧ first w=decide (i=0) ∧ last w=decide (i+1=s)) →
    (∀ z,z<Bc-1 → stationarySlotOld gr (returned z)=stationarySlotOld gr (inlet z)) →
    (∀ z,Bparent≤z → z≤Bc-2 → bp (returned z)=decide (z=Bparent)) ∧
    ∀ i<s,let w:=returned (Bparent+Int.ofNat i)
      token w=true ∧ first w=decide (i=0) ∧ last w=decide (i+1=s) := by
  intro gr bpRead bp token first last guide header rawHeld
  constructor
  · intro z lo hi
    have below : z<Bc-1 :=by omega
    have notRight : z≠Bc-1 :=by omega
    have readHeld : bpRead (returned z)=bpRead (inlet z) :=by
      unfold bpRead texRefinedActualFullBpRead
      rw [rawHeld z below]
    have before:=guide z lo (by omega)
    change decide (bpRead (returned z)=(1:Fin 2))=decide (z=Bparent)
    rw [readHeld,before]
    by_cases origin:z=Bparent <;> simp [origin,notRight]
  · intro i cap
    let z:=Bparent+Int.ofNat i
    have bound : i+1< s+(4*L+1+(k+2)*m) :=by
      have tail : 0<(k+2)*m :=Nat.mul_pos (by omega) mp
      omega
    have lower : z+1<Bc :=by
      unfold z
      rw [layout]
      have leftCast : Int.ofNat (i+1)=Int.ofNat i+1 :=(Int.ofNat_add_ofNat i 1).symm
      have rightCast : Int.ofNat (s+(4*L+1+(k+2)*m))=Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m) :=
        (Int.ofNat_add_ofNat _ _).symm
      rw [Int.add_assoc Bparent (Int.ofNat i) 1,←leftCast,Int.add_assoc Bparent (Int.ofNat s) (Int.ofNat (4*L+1+(k+2)*m)),←rightCast]
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _
    have below : z<Bc-1 :=by omega
    have fields := rawHeld z below
    have t : token (returned z)=token (inlet z) :=by
      unfold token texActualSharedUnitTokenMaterial
      rw [fields]
    have f : first (returned z)=first (inlet z) :=by
      unfold first
      rw [fields]
    have l : last (returned z)=last (inlet z) :=by
      unfold last
      rw [fields]
    change token (returned z)=true ∧ first (returned z)=decide (i=0) ∧ last (returned z)=decide (i+1=s)
    rw [t,f,l]
    exact header i cap

end TwoTapes.Physical.Preparation
