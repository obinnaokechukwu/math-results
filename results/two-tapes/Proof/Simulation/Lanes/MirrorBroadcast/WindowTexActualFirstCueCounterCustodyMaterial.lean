module
public import WindowTexActualBpProtectedCounterFieldsMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual initialized counter is in the parent corridor,
strictly beyond W-high, not in the child-written or stationary
cue interval. This is independent of any B digit values. -/
theorem texActualEnlargedFirstMovingCounterCoordinatesMaterial
    (s blocks : Nat) (positive : 0<s) (blocksRoom : 10≤blocks) (Bp : Int) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let n:=2*(2*m)+1
    0<u ∧ W+Int.ofNat (6*m)<ALo ∧ ALo+Int.ofNat (u-1)=Bc-2 ∧
    (∀ i<u, ALo+Int.ofNat i<Bc-1 ∧
      ∀ j<n, ALo+Int.ofNat i≠Dleft+Int.ofNat j) :=by
  intro L m u Dp W Bc ALo Dleft n
  have up:0<u:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have mp:0<m:=Nat.two_pow_pos _
  have fit:u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have expFit:texShortExponent s≤s:=by unfold texShortExponent; omega
  have mFit:m≤L:=Nat.pow_le_pow_right (by decide : 0<2) expFit
  have big:12*m≤(blocks+2)*m:=Nat.mul_le_mul_right m (by omega)
  have bigZ:Int.ofNat (12*m)≤Int.ofNat ((blocks+2)*m):=Int.ofNat_le.mpr big
  have fitZ:Int.ofNat u≤Int.ofNat (2*m):=Int.ofNat_le.mpr fit
  have mpZ:0<Int.ofNat m:=Int.ofNat_lt.mpr mp
  have mFitZ:Int.ofNat m≤Int.ofNat L:=Int.ofNat_le.mpr mFit
  have alc : ALo+Int.ofNat (u-1)=Bc-2:=by dsimp only [ALo]; omega
  have bound:W+Int.ofNat (6*m)<ALo:=by
    dsimp only [W,ALo,Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤u by omega)] at bigZ fitZ mpZ ⊢
    omega
  refine ⟨up,bound,alc,?_⟩
  intro i hi
  have low:ALo≤ALo+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.natCast_nonneg i)
  have upper:ALo+Int.ofNat i≤Bc-2:=by
    rw [←alc]
    exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
  refine ⟨by omega,?_⟩
  intro j hj eq
  have jBound : Int.ofNat j≤Int.ofNat (4*m):=Int.ofNat_le.mpr (by dsimp [n] at hj; omega)
  have below:Dleft+Int.ofNat j<W+Int.ofNat (6*m):=by
    dsimp only [Dleft,W]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at mFitZ jBound ⊢
    omega
  rw [←eq] at below
  omega

/-- The exact old startup, guided projection, Bp protected tuple,
child/reset raw exterior and cue raw exterior agree on the actual
three counter observations in the physical initialized stripe. -/
theorem texActualFirstCueCounterCustodyMaterial {p b h : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (old before reached reset cue : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (s blocks : Nat) (positive : 0<s) (blocksRoom : 10≤blocks) (Bp : Int) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let n:=2*(2*m)+1
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    (∀ z,stationarySlotOld gr (before z)=stationarySlotOld gr (old z)) →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (reached z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    (∀ z,z<Bc-1 → stationarySlotOld gr (reset z)=stationarySlotOld gr (reached z)) →
    (∀ z,(∀ j<n,z≠Dleft+Int.ofNat j) → stationarySlotOld gr (cue z)=stationarySlotOld gr (reset z)) →
    ∀ i<u,let z:=ALo+Int.ofNat i
      F.digit (cue z)=F.digit (old z) ∧ F.lo (cue z)=F.lo (old z) ∧ F.hi (cue z)=F.hi (old z) :=by
  intro L m u Dp Bc ALo Dleft n gr F oldNew bpHeld resetHeld cueHeld i hi z
  have coords:= (texActualEnlargedFirstMovingCounterCoordinatesMaterial s blocks positive blocksRoom Bp).2.2.2 i hi
  have a:=texActualCounterFieldsOfOldWordMaterial hg h0 hc hb hp hB hd hr (before z) (old z) (oldNew z)
  have b:=texActualBpProtectedCounterFieldsMaterial hg h0 hc hb hp hB hd hr (reached z) (before z) (bpHeld z)
  have c:=texActualCounterFieldsOfOldWordMaterial hg h0 hc hb hp hB hd hr (reset z) (reached z) (resetHeld z coords.1)
  have d:=texActualCounterFieldsOfOldWordMaterial hg h0 hc hb hp hB hd hr (cue z) (reset z) (cueHeld z coords.2)
  exact ⟨d.1.trans (c.1.trans (b.1.trans a.1)),d.2.1.trans (c.2.1.trans (b.2.1.trans a.2.1)),
    d.2.2.trans (c.2.2.trans (b.2.2.trans a.2.2))⟩

end TwoTapes.Physical.Preparation
