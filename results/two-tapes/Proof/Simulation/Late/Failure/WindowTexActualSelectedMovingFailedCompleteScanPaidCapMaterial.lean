module
public import WindowTexActualMovingEndingAndFailedScanTariffMaterial
public import WindowTexActualEnlargedMovingEndingGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact complete scan clock on the actual ordinary failed moving route,
including its paid range7 clear+scan and range19 branch advance. -/
theorem texActualSelectedMovingFailedCompleteScanPaidCapMaterial
    (s k K n:Nat)(positive:0<s)(Kroom:8≤K)(ordinary:1+n+1<2^texShortScale s)
    (A1 Bp:Int)(ownsA ownsB writesA writesB:Int→Prop):
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let D0:=Bp+Int.ofNat s
    let W:=D0+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let stopped:=1+n
    (∀ z,A1≤z→ z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z→ z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    let scanPaid:=(u+u)+(stopped*(1+(4*u+3+K*m))+1)
    let scanTail:=((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)
    scanPaid+scanTail≤(5*K+150+6*(k+10+2)+56*k)*L := by
  intro L m u D0 W Bc ALo stopped aRect bRect scanPaid scanTail
  have live:1+n<2^texShortScale s:=by omega
  obtain ⟨mp,half,up,uCap,width,far,high,_sign,_allB,_allA,_home,_stage,_arith,_grant,_saved⟩:=
    texActualEnlargedMovingEndingGrantsMaterial s k K n positive Kroom live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have mL:m≤L:=by change 2*m≤L at half; omega
  have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
  have Wbp:Bp≤W:=by
    change Bp≤Bp+Int.ofNat s+Int.ofNat (4*L+1)
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg s)).trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  have near:W≤ALo:=by
    change W+Int.ofNat (6*m)<ALo at far
    exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)).trans far.le
  have layout:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1:=by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)=_
    have h:Int.ofNat (4*L+1)=Int.ofNat (4*L)+1:=(Int.ofNat_add_ofNat _ _).symm
    rw [h,←Int.add_assoc]
  have bound:=texActualMovingFailedScanBranchPaidCapMaterial k (k+10) K s L m u stopped A1 Bp W Bc ALo
    mp mL up uCap sL width live layout rfl high (Wbp.trans near)
  have notLast:¬stopped+1=2^u:=by
    intro eq
    exact (Nat.ne_of_lt ordinary) eq
  change scanPaid+(((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u)+
    (if stopped+1=2^u then ((A1+Int.ofNat (stopped*(K*m)))-A1).toNat+1+((ALo-Bp).toNat+1) else 1+K*m)≤
    (5*K+150+6*(k+10+2)+56*k)*L at bound
  rw [ite_eq_right notLast] at bound
  change scanPaid+((((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u)+(1+K*m))≤_
  exact (Nat.add_assoc scanPaid _ _) ▸ bound

end TwoTapes.Physical.Preparation
