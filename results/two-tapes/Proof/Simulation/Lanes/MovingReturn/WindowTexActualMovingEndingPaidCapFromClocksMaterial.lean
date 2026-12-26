module
public import WindowTexActualMovingEndingAndFailedScanTariffMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The genuine ending scalar uses actual clock equalities before
substitution into the selected physical endpoint. The common bank
result holds the exact paid values; no whole controller is unfolded
for this arithmetic associativity. -/
theorem texActualMovingEndingPaidCapFromClocksMaterial
    (k blocks K s L m u j rPaid wPaid bPaid dPaid fPaid hPaid:Nat) (W Bc ALo baseB:Int)
    (mp:0<m) (mL:m≤L) (up:0<u) (uCap:u≤2*m) (sL:s≤L)
    (width:2^u*m=L) (live:j<2^u)
    (layout:Bc=W+Int.ofNat ((blocks+2)*m))
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (baseLow:W≤baseB) (baseHigh:baseB≤Bc-1) (near:W≤ALo)
    (resetClock:rPaid=(((Bc-1)-baseB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1))+u+u+(j*(2*u+1+K*m)+2*u))
    (wallClock:wPaid=(ALo-W).toNat+1+1+1+1+(6*m+1))
    (failedClock:fPaid=((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1))
    (homeClock:hPaid=s+4*L+1+6*m+1)
    (laneCap:bPaid≤k*((102+3*K+2*k)*L))
    (decisionCap:dPaid≤(2*blocks+3)*m) :
    (if j+1=2^u then 1 else m+4)+(rPaid+wPaid+bPaid+dPaid+(if j+1=2^u then hPaid else fPaid))≤
      (5*blocks+4*K+86+k*(102+3*K+2*k))*L := by
  rw [resetClock,wallClock,failedClock,homeClock]
  simpa only [Nat.add_assoc] using texActualMovingEndingPaidCapMaterial k blocks K s L m u j bPaid dPaid W Bc ALo baseB
    mp mL up uCap sL width live layout high baseLow baseHigh near laneCap decisionCap

end TwoTapes.Physical.Preparation
