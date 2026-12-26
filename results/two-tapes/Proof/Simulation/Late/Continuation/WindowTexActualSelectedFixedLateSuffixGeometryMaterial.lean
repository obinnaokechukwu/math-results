module
public import WindowTexActualSelectedArithmeticScaleMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule

/-- Literal enlarged physical late-frame addresses for the original
logical scale. All arithmetic follows from the actual physical width
n=k+10 and exact original exponent; no assumed future station. -/
theorem texActualSelectedFixedLateSuffixGeometryMaterial (k K s:Nat) (positive:0<s) (room:8≤K) (Bp:Int):
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let blocks:=k+10
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    0<m ∧ 0<u ∧ 0<K*m ∧ e<s ∧ e=s-decrement s ∧ 2^u=arity s ∧ L=2^u*m ∧
      u≤2*m ∧ B0+Int.ofNat (m-1)=Bc-2 ∧ Bp≤Bc-2 ∧ Bp+Int.ofNat s≤Bc-1 ∧
      ALo+Int.ofNat (u-1)=Bc-2 ∧ Bp+Int.ofNat s+Int.ofNat (4*L)<ALo ∧
      (∀ i<s,Bp+Int.ofNat i<Bc-1) ∧ Bp≤B0 :=by
  intro L e m u blocks B0 Bc ALo
  have mp:0<m:=Nat.two_pow_pos _
  have scale:=texActualSelectedArithmeticScale s positive
  have up:0<u:=scale.1
  have strict:e<s:=by
    have sum:=scale.2.2.1
    omega
  have physical:=texActualPhysicalShortScaleMatchesScheduleMaterial s
  have frame:=texLiteralAllocatorWidthTimesSlots s
  have fit:u≤2*m:=frame.2
  have tilePos:0<(blocks+1)*m:=Nat.mul_pos (Nat.succ_pos _) mp
  have tiles:(blocks+2)*m=(blocks+1)*m+m:=by
    change (blocks+1+1)*m=_
    rw [Nat.add_mul,Nat.one_mul]
  have inner:((blocks+1)*m-1)+(m-1)+2=(blocks+2)*m:=by rw [tiles]; omega
  have align:B0+Int.ofNat (m-1)=Bc-2:=by
    dsimp only [B0,Bc]
    have cast:=congrArg Int.ofNat inner
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have large:12*m≤(blocks+2)*m:=Nat.mul_le_mul_right m (by dsimp [blocks]; omega)
  have largeInt:Int.ofNat (12*m)≤Int.ofNat ((blocks+2)*m):=Int.ofNat_le.mpr large
  have fitInt:Int.ofNat u≤Int.ofNat (2*m):=Int.ofNat_le.mpr fit
  have subInt:Int.ofNat (u-1)≤Int.ofNat u:=Int.ofNat_le.mpr (Nat.sub_le _ _)
  have mInt:0<Int.ofNat m:=Int.ofNat_lt.mpr mp
  have low:ALo+Int.ofNat (u-1)=Bc-2:=by dsimp only [ALo]; omega
  have shortLo:Bp≤B0:=by
    dsimp only [B0]
    have sn:0≤Int.ofNat s:=Int.natCast_nonneg _
    have bn:0≤Int.ofNat (4*L+1+((blocks+1)*m-1)):=Int.natCast_nonneg _
    omega
  have parentSpan:Bp≤Bc-2:=by
    have nn:0≤Int.ofNat (m-1):=Int.natCast_nonneg _
    omega
  have span:Bp+Int.ofNat s≤Bc-1:=by
    dsimp only [Bc]
    have enough:Int.ofNat 1≤Int.ofNat (4*L+1+(blocks+2)*m):=Int.ofNat_le.mpr (by omega)
    change (1:Int)≤Int.ofNat (4*L+1+(blocks+2)*m) at enough
    omega
  have separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo:=by
    dsimp only [ALo,Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at largeInt fitInt subInt mInt ⊢
    omega
  have header:∀ i<s,Bp+Int.ofNat i<Bc-1:=by
    intro i hi
    have h:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
    omega
  exact ⟨mp,up,Nat.mul_pos (by omega) mp,strict,physical.2.1,physical.2.2,frame.1.symm,fit,align,parentSpan,span,low,separate,header,shortLo⟩

end TwoTapes.Physical.Preparation
