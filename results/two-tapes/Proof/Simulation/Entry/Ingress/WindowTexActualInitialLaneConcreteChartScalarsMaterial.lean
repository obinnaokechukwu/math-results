module
public import WindowTexActualInitialLaneConcreteAddressBridgeMaterial
public import WindowTexActualInitialSignedStationaryGeometryMaterial
public import WindowTexActualSelectedLaneSuffixMeasuredAssemblyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact genuine concrete W/sign/trailing geometry, separated from physical
proofs so no tape definitions enter arithmetic normalization. -/
theorem texActualInitialLaneConcreteChartScalarsMaterial
    (Bp Dp Bc B0 : Int) (k K s u m L j N q : Nat)
    (kp : 0<k) (lane : j<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m)
    (Kroom : 8≤K) (scale : L=(N+2)*m) (header : s+1≤L)
    (parentPose : Dp=Bp+Int.ofNat s)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2) :
    let n:=k+10
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let mirror:=W+Int.ofNat ((n+2)*m)-2
    let used:=if q<2*L then 2*L-q else q-2*L
    let negative:=decide (q<2*L)
    let sign:=W+Int.ofNat (8*m+1+j)
    let trailing:=signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (!negative)) (3*m)
    used≤m →
    0<L ∧ W=Dp+Int.ofNat (4*L+1) ∧ Bc-2=mirror ∧
    Dp+Int.ofNat (4*L)<B0 ∧ W+Int.ofNat (6*m)<B0 ∧ W+Int.ofNat (6*m)<sign ∧ sign<mirror ∧
    2*L≤q+m ∧ q≤2*L+m ∧ trailing≤Dp+Int.ofNat (4*L) := by
  intro n W mirror used negative sign trailing usedFit
  obtain ⟨two,_,_,wPose,hPose,stationGap,wGap,qLower,qUpper⟩:=
    texActualInitialLaneConcreteAddressBridgeMaterial Bp Dp Bc B0 k K s u m L j N q kp lane mp up uScale
      Kroom scale header parentPose layout shortHigh usedFit
  have geom:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L j kp lane mp up uScale two header
  have signLo : W+Int.ofNat (6*m)<sign :=
    (Int.add_le_add_left (Int.ofNat_le.mpr (show 6*m≤8*m by omega)) W).trans_lt geom.2.2.1
  have signB0 : sign<B0 := by
    let B0':=W+Int.ofNat ((n+1)*m-1)
    have p : Bc=B0+Int.ofNat (m+1) := by
      simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤m),Int.natCast_add] at shortHigh ⊢
      omega
    have pp : W+Int.ofNat ((n+2)*m)=B0'+Int.ofNat (m+1) := geom.1
    have bcEq : Bc=W+Int.ofNat ((n+2)*m) := by
      change Bc-2=W+Int.ofNat ((n+2)*m)-2 at hPose
      omega
    rw [←bcEq,p] at pp
    have eq : B0=B0' := by omega
    rw [eq]
    exact geom.2.2.2.1
  have signHi : sign<mirror := signB0.trans_le ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le (m-1)))).trans (shortHigh.trans hPose).le)
  obtain ⟨_,_,_,stroke,_⟩:=texActualInitialSignedStationaryGeometryMaterial Dp (N+2) m L q used (by omega) mp scale qLower qUpper usedFit negative
  exact ⟨by omega,wPose,hPose,stationGap,wGap,signLo,signHi,qLower,qUpper,(stroke (3*m) le_rfl).2⟩

theorem texActualInitialLaneConcreteClocksPositiveMaterial (k K N m L q used lane dist j j2 : Nat) :
    let P : TexActualSelectedLaneSuffixClocksMaterial:=
      ⟨m+dist+1,20*m+K*m+3,N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1),
        1+(K*m+1),(k+10+12)*m+lane+2,(8*m+1+lane)+4*L+3,K*m+1,
        q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(K*m+3)+1),
        (4*L-j+1)+(4*L+1)+((N+1)*(K*m)+1),(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2)),6*m+4*L+3⟩
    0<P.reach ∧ 0<P.reflect ∧ 0<P.broadcast ∧ 0<P.cleanup ∧ 0<P.sign ∧
      0<P.high ∧ 0<P.advance ∧ 0<P.incoming ∧ 0<P.clear ∧ 0<P.stage ∧ 0<P.back := by
  intro P
  dsimp [P]
  omega

end TwoTapes.Physical.Preparation
