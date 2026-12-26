module
public import WindowTexActualMovingWholeSlotRectGrantMaterial
public import WindowTexActualSelectedFirstIngressChildFrameLeasesMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Real moving return entire slot, B short/cross/header/record/decision
leases on the original enlarged parent rectangle. Exact physical geometry
and true selected allocator scale, no future execution. -/
theorem texActualEnlargedMovingReturnGrantsMaterial (s k K j:Nat)
    (positive:0<s) (Kroom:8≤K) (live:j<2^texShortScale s)
    (A1 Bp:Int) (ownsA ownsB writesA writesB:Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let blocks:=k+10
    let SB:=blocks+15
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat (SB*L) → ownsB z∧writesB z) →
    0<m ∧ e≤m ∧ 0<u ∧ u≤2*m ∧
    Bc=W+Int.ofNat ((blocks+2)*m) ∧ B0+Int.ofNat (m-1)=Bc-2 ∧ ALo+Int.ofNat (u-1)=Bc-2 ∧
    (∀ i<K*m,ownsA (Aj+Int.ofNat i)∧writesA (Aj+Int.ofNat i)) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat i)) ∧
    (∀ i<max e 1,writesB (Bc+Int.ofNat i)) ∧
    (∀ z,W≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m) → ownsB z∧writesB z) ∧
    (∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) ∧
    (∀ i≤6*m,writesB (W+Int.ofNat i)) ∧
    (∀ i<u,ownsB (ALo+Int.ofNat i)) ∧
    (ownsB (Bc-1)∧writesB (Bc-1)) :=by
  intro L e m u blocks SB Aj W B0 Bc ALo aRect bRect
  obtain ⟨mp,half,_stage,_bLease,_sign,saveFit⟩:=
    texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have hhalf:2*m≤L:=half
  have mL:m≤L:=by omega
  have ep:e≤m:=Nat.le_of_lt Nat.lt_two_pow_self
  have up:0<u:=(texActualSelectedArithmeticScale s positive).1
  have uCap:u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
  have mulBound:(blocks+2)*m≤(blocks+2)*L:=Nat.mul_le_mul_left (blocks+2) mL
  have SBexpand:SB*L=(blocks+2)*L+13*L:=by
    dsimp only [SB]
    rw [show blocks+15=blocks+2+13 by omega,Nat.add_mul]
  have size:s+4*L+1+(blocks+2)*m+e+4*m<SB*L:=by
    rw [SBexpand]
    omega
  have bRoom:s+4*L+1+(blocks+2)*m≤SB*L:=by omega
  have frame:=texActualSelectedFirstIngressChildFrameLeasesMaterial s blocks K positive Kroom A1 Bp ownsA ownsB writesA writesB bRoom aRect bRect
  have layout:Bc=W+Int.ofNat ((blocks+2)*m):=by
    dsimp only [Bc,W]
    have cast:Int.ofNat (4*L+1+(blocks+2)*m)=Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m):=(Int.ofNat_add_ofNat _ _).symm
    rw [cast]
    omega
  have aHigh:ALo+Int.ofNat (u-1)=Bc-2:=by dsimp only [ALo]; omega
  have top:Bc+Int.ofNat e+Int.ofNat (4*m)<Bp+Int.ofNat (SB*L):=by
    have cap:Int.ofNat (s+4*L+1+(blocks+2)*m+e+4*m)<Int.ofNat (SB*L):=Int.ofNat_lt.mpr size
    have c1:Int.ofNat (s+4*L+1+(blocks+2)*m+e+4*m)=
        Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)+Int.ofNat e+Int.ofNat (4*m):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    rw [c1] at cap
    dsimp only [Bc]
    omega
  have base: Bp≤W:=by
    dsimp only [W]
    have hs:0≤Int.ofNat s:=Int.natCast_nonneg _
    have hl:0≤Int.ofNat (4*L+1):=Int.natCast_nonneg _
    omega
  have corridor (z:Int)(lo:W≤z)(hi:z≤Bc+Int.ofNat e+Int.ofNat (4*m)):ownsB z∧writesB z:=
    bRect z (base.trans lo) (hi.trans_lt top)
  have wallFit:W+Int.ofNat (8*m)≤Bc-1:=by rw [layout]; exact saveFit
  have bPos:0≤Int.ofNat e+Int.ofNat (4*m):=by
    have h1:0≤Int.ofNat e:=Int.natCast_nonneg _
    have h2:0≤Int.ofNat (4*m):=Int.natCast_nonneg _
    omega
  have bcTop:Bc≤Bc+Int.ofNat e+Int.ofNat (4*m):=by omega
  have clearance:W+Int.ofNat (8*m)≤Bc+Int.ofNat e+Int.ofNat (4*m):=by omega
  have whole:=texActualMovingWholeSlotRectGrantMaterial s K j live A1 ownsA writesA aRect
  refine ⟨mp,ep,up,uCap,layout,frame.1.2.2.1,aHigh,whole,frame.1.2.2.2.2.2.1,?_,
    fun i hi=>(frame.2.2.1 i hi).1,fun i hi=>(frame.2.2.1 i (by omega)).2,corridor,
    fun i hi=>(frame.2.2.2.1 i hi).2,?_,?_,frame.2.1⟩
  · intro i hi
    have castI:Int.ofNat i≤Int.ofNat (8*m):=Int.ofNat_le.mpr (by omega)
    have nn:0≤Int.ofNat i:=Int.natCast_nonneg _
    exact (corridor _ (by omega) (by omega)).1
  · intro i hi
    have lower:W≤W+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have upper:W+Int.ofNat i≤W+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact (corridor _ lower (upper.trans clearance)).2
  · intro i hi
    have castU:Int.ofNat (u-1)≤Int.ofNat (8*m):=Int.ofNat_le.mpr (by omega)
    have castI:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
    have nn:0≤Int.ofNat i:=Int.natCast_nonneg _
    have strong: u-1+3≤8*m:=by omega
    have castStrong:Int.ofNat (u-1)+3≤Int.ofNat (8*m):=by
      have h:Int.ofNat (u-1+3)≤Int.ofNat (8*m):=Int.ofNat_le.mpr strong
      have eq:Int.ofNat (u-1+3)=Int.ofNat (u-1)+3:=(Int.ofNat_add_ofNat _ _).symm
      rw [eq] at h
      exact h
    exact (corridor _ (by dsimp only [ALo]; omega) (by dsimp only [ALo]; omega)).1

end TwoTapes.Physical.Preparation
