module
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial
public import WindowTexActualEnlargedLocalArenaGeometryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual raw parent B hold below the physical caller cell
transports the original selected stationary endpoint through the
already attained strict child and its real reset. The original
startup field comes from the same acquired raw first-stop. No
outer temporary guide or virtual data equality is inferred. -/
theorem texActualFirstResetStationaryEndpointFromRawCustodyMaterial
    {a p b r q:Nat}(hp:0<p)(b0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<r)
    (parent reached reset:Configuration q a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (Dp cutoff:Int) (L:Nat) (separate:Dp+Int.ofNat (4*L)<cutoff) :
    let observe:=texActualSelectedStationaryEndpointObserveMaterial (a:=a) hp b0 hc hb hB hd hh hr hg
    let gr:=texEpochRecordGuidePos hg
    (∀z,observe (some (.inr (reached.tapeB z)))=observe (some (.inr (parent.tapeB z)))) →
    (∀z,z<cutoff → stationarySlotOld gr (reset.tapeB z)=stationarySlotOld gr (reached.tapeB z)) →
    ∀i≤4*L,observe (some (.inr (reset.tapeB (Dp+Int.ofNat i))))=observe (some (.inr (parent.tapeB (Dp+Int.ofNat i)))) :=by
  intro observe gr initial raw i hi
  let z:=Dp+Int.ofNat i
  have below:z<cutoff:=(Int.add_le_add_left (Int.ofNat_le.mpr hi) _).trans_lt separate
  have here:observe (some (.inr (reset.tapeB z)))=observe (some (.inr (reached.tapeB z))):=by
    unfold observe texActualSelectedStationaryEndpointObserveMaterial
    dsimp only
    rw [raw z below]
  exact here.trans (initial z)

/-- Actual enlarged physical arena separates the entire original
stationary interval from both caller and first paid counter-low.
This is the same fixed n=k+10 geometry, no logical lane change. -/
theorem texActualFirstStationaryIntervalSeparatedMaterial
    (Bp:Int)(k K s u m L:Nat)
    (kp:0<k)(mp:0<m)(up:0<u)(uScale:u≤2*m)(two:2*m≤L)(header:s+1≤L) :
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    Dp+Int.ofNat (4*L)<Bc-1 ∧ Dp+Int.ofNat (4*L)<ALo :=by
  intro Dp Bc ALo
  have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L 0 kp kp mp up uScale two header
  let W:=Dp+Int.ofNat (4*L+1)
  let sign:=W+Int.ofNat (8*m+1+0)
  have signLow:W+Int.ofNat (8*m)<sign:=geo.2.2.1
  have signArith:sign<ALo:=by
    have eq:Bc=W+Int.ofNat ((k+10+2)*m):=by
      dsimp [Bc,W,Dp]
      omega
    change sign<Bc-2-Int.ofNat (u-1)
    rw [eq]
    exact geo.2.2.2.2.1
  have signCaller:sign<Bc-1:=by
    have eq:Bc=W+Int.ofNat ((k+10+2)*m):=by
      dsimp [Bc,W,Dp]
      omega
    rw [eq]
    exact geo.2.2.2.2.2.1
  have first:Dp+Int.ofNat (4*L)<W+Int.ofNat (8*m):=by
    dsimp [W]
    omega
  exact ⟨first.trans (signLow.trans signCaller),first.trans (signLow.trans signArith)⟩

end TwoTapes.Physical.Preparation
