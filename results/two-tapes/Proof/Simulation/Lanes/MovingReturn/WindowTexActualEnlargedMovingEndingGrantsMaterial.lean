module
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
public import WindowTexActualEnlargedFirstMovingCounterWriteGrantMaterial
public import WindowTexActualMovingWholeSlotRectGrantMaterial
public import WindowTexActualFirstCounterWriteKeepsWholeWindowMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact enlarged parent writable rectangle covers the actual
post writeback and failure route. The logical k lanes and physical
k+10 reserve remain distinct, and the arithmetic stripe lies strictly
after all live W/sign cells. No additional local leases are assumed. -/
theorem texActualEnlargedMovingEndingGrantsMaterial
    (s k K n:Nat) (positive:0<s) (Kroom:8≤K) (live:1+n<2^texShortScale s)
    (A1 Bp:Int) (ownsA ownsB writesA writesB:Int → Prop):
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let D0:=Bp+Int.ofNat s
    let W:=D0+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let Aj:=A1+Int.ofNat ((1+n)*(K*m))
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    0<m∧2*m≤L∧0<u∧u≤2*m∧2^u*m=L∧
    W+Int.ofNat (6*m)<ALo∧ALo+Int.ofNat (u-1)=Bc-2∧
    (∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)≤Bc-1)∧
    (∀ z,Bp≤z → z≤Bc-1 → ownsB z∧writesB z)∧
    (∀ i<2^u,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t))∧writesA (A1+Int.ofNat (i*(K*m)+t)))∧
    (∀ z,A1≤z → (z≤Aj∨z≤A1+Int.ofNat (6*m)) → ownsA z)∧
    (∀ i≤6*m,writesA (A1+Int.ofNat i))∧
    (∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i))∧
    (ownsA Aj∧writesA Aj)∧writesB (W+Int.ofNat (7*m+1)) := by
  intro L m u D0 W Bc ALo Aj aRect bRect
  obtain ⟨mp,half,_,_,signBound,_⟩:=texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp
    ownsA ownsB writesA writesB aRect bRect
  obtain ⟨up,far,high,digits⟩:=texActualEnlargedFirstMovingCounterCoordinatesMaterial s (k+10) positive (by omega) Bp
  have coordEq:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m):=by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)=_
    rw [Int.add_assoc]
    exact congrArg (fun z:Int=>Bp+Int.ofNat s+z) (Int.ofNat_add_ofNat _ _)
  change W+Int.ofNat (6*m)<(Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m))-2-Int.ofNat (u-1) at far
  rw [←coordEq] at far
  change W+Int.ofNat (6*m)<ALo at far
  change (Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m))-2-Int.ofNat (u-1)+Int.ofNat (u-1)=
    (Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m))-2 at high
  rw [←coordEq] at high
  change ALo+Int.ofNat (u-1)=Bc-2 at high
  have digitBound(i:Nat)(hi:i<u):ALo+Int.ofNat i<Bc-1:=by
    have h: (Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m))-2-Int.ofNat (u-1)+Int.ofNat i<
      (Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+10+2)*m))-1:=(digits i hi).1
    rw [←coordEq] at h
    exact h
  have width:2^u*m=L:=(texLiteralAllocatorWidthTimesSlots s).1
  have uCap:u≤2*m:=(texLiteralAllocatorWidthTimesSlots s).2
  have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
  have mL:m≤L:=by omega
  have bound:(s+4*L+1+(k+10+2)*m)≤(k+10+15)*L:=by
    have mul:=Nat.mul_le_mul_left (k+10+2) mL
    have wide:(k+10+15)*L=(k+10+2)*L+13*L:=by
      rw [show k+10+15=k+10+2+13 by omega,Nat.add_mul]
    omega
  have bcTop:Bc≤Bp+Int.ofNat ((k+10+15)*L):=by
    have cast:=Int.ofNat_le.mpr bound
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)≤_
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast ⊢
    omega
  have allB(z:Int)(lo:Bp≤z)(hi:z≤Bc-1):ownsB z∧writesB z:=bRect z lo (by omega)
  have allA(i:Nat)(hi:i<2^u)(t:Nat)(ht:t<K*m):ownsA (A1+Int.ofNat (i*(K*m)+t))∧writesA (A1+Int.ofNat (i*(K*m)+t)):=by
    have one:=texActualMovingWholeSlotRectGrantMaterial s K i hi A1 ownsA writesA aRect t ht
    change ownsA (A1+Int.ofNat (i*(K*m))+Int.ofNat t)∧writesA (A1+Int.ofNat (i*(K*m))+Int.ofNat t) at one
    have addr:A1+Int.ofNat (i*(K*m))+Int.ofNat t=A1+Int.ofNat (i*(K*m)+t):=by
      rw [Int.add_assoc]
      exact congrArg (fun z:Int=>A1+z) (Int.ofNat_add_ofNat _ _)
    rw [addr] at one
    exact one
  have six:6*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  have total:(2^u)*(K*m)=K*L:=calc
    _=K*(2^u*m):=by ac_rfl
    _=_:=congrArg (fun t:Nat=>K*t) width
  have idx:(1+n)*(K*m)<K*L:=by
    rw [←total]
    exact Nat.mul_lt_mul_of_pos_right live (Nat.mul_pos (by omega) mp)
  have firstidx:6*m<K*L:=by
    have bound:K*m≤K*L:=Nat.mul_le_mul_left K mL
    exact six.trans_le bound
  have aTop:Aj<A1+Int.ofNat (K*L):=Int.add_lt_add_left (Int.ofNat_lt.mpr idx) _
  have firstTop:A1+Int.ofNat (6*m)<A1+Int.ofNat (K*L):=Int.add_lt_add_left (Int.ofNat_lt.mpr firstidx) _
  have bpW:Bp≤W:=by
    dsimp only [W,D0]
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg (4*L+1)))
  have hlo:W≤ALo:=by
    have nonneg:0≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  refine ⟨mp,half,up,uCap,width,far,high,signBound,allB,allA,?_,?_,?_,?_,?_⟩
  · intro z lo upper
    exact (aRect z lo (upper.elim (fun h=>h.trans_lt aTop) (fun h=>h.trans_lt firstTop))).1
  · intro i hi
    have raw:=allA 0 (Nat.two_pow_pos _) i (hi.trans_lt six)
    simpa only [Nat.zero_mul,Nat.zero_add] using raw.2
  · intro i hi
    have lo:ALo≤ALo+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.natCast_nonneg i)
    exact allB _ (bpW.trans (hlo.trans lo)) (digitBound i hi).le
  · have raw:=allA (1+n) live 0 (Nat.mul_pos (by omega) mp)
    simpa only [Nat.add_zero] using raw
  · have savedBound:7*m+1≤8*m:=by omega
    have raw:=texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
    have saved:W+Int.ofNat (8*m)≤Bc-1:=raw.2.2.2.2.2
    exact (allB _ (bpW.trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg (7*m+1))))
      ((Int.add_le_add_left (Int.ofNat_le.mpr savedBound) W).trans saved)).2

end TwoTapes.Physical.Preparation
