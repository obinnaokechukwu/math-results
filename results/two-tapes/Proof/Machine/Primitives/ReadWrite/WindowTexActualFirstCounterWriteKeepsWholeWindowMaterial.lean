module
public import WindowTexActualFirstCueCounterCustodyMaterial
public import WindowTexActualSelectedFirstCounterWriteProtectedObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The corrected first-ready arithmetic low digit lies strictly beyond the
entire measured W payload, saved strip, and all k sign cells. This follows
from the literal enlarged geometry and the native scale bound, without
assuming any B value or adding a row to the selected ready bank. -/
theorem texActualEnlargedFirstCounterBeyondAllWindowSignCellsMaterial
    (s k:Nat) (positive:0<s) (Bp:Int) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    W+Int.ofNat (8*m+k)<ALo :=by
  intro L m u Dp W Bc ALo
  have up:0<u:=(texActualEnlargedFirstMovingCounterCoordinatesMaterial s (k+10) positive (by omega) Bp).1
  have mp:0<m:=Nat.two_pow_pos _
  have fit:u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have km:k≤k*m:=by
    have p:=Nat.mul_le_mul_left k (Nat.succ_le_of_lt mp)
    simpa only [Nat.mul_one] using p
  have kmZ:Int.ofNat k≤Int.ofNat (k*m):=Int.ofNat_le.mpr km
  have mpZ:0<Int.ofNat m:=Int.ofNat_lt.mpr mp
  have fitZ:Int.ofNat u≤Int.ofNat (2*m):=Int.ofNat_le.mpr fit
  have expand:(k+10+2)*m=k*m+12*m:=by
    rw [Nat.add_mul,Nat.add_mul]
    omega
  dsimp only [W,ALo,Bc]
  rw [expand]
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤u by omega)] at kmZ mpZ fitZ ⊢
  omega

/-- Every raw word on or before the actual W sign stripe stays byte-exact
through the corrected counter's one paid write and the read-only decision. -/
theorem texActualFirstCounterWriteKeepsWholeWindowMaterial {p b r:Nat}
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<r)
    (s k:Nat) (positive:0<s) (Bp:Int)
    (before after:Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    after=overwrite before ALo (F.put (before ALo) true) →
    ∀ z,z≤W+Int.ofNat (8*m+k) → after z=before z :=by
  intro L m u Dp W Bc ALo F exactWrite z hz
  have gap:=texActualEnlargedFirstCounterBeyondAllWindowSignCellsMaterial s k positive Bp
  have neq:z≠ALo:=ne_of_lt (hz.trans_lt gap)
  rw [exactWrite]
  unfold overwrite
  rw [ite_eq_right neq]

end TwoTapes.Physical.Preparation
