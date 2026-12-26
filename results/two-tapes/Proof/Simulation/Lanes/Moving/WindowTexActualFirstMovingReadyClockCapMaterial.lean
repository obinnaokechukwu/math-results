module
public import WindowTexActualInitialMovingReadyPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal existing readiness cap, unchanged by the corrected
first-counter row (no added tick). Pure clock arithmetic is kept
separate from large dependent physical row elaboration. -/
theorem texActualFirstMovingReadyClockCapMaterial (n m p e : Nat)
    (np : 10≤n) (mp : 0<m) (pCap : p≤(n+6)*m) (rCap : e≤(n-6+2)*m) :
    p+3*m+(4*m+2+4*m+1)+e≤(2*n+16)*m :=by
  have eCap:(n-6+2)*m=(n-4)*m:=by congr 1; omega
  rw [eCap] at rCap
  rw [show (2*n+16)*m=(n+6)*m+(n-4)*m+14*m by
    have e:n+6+(n-4)+14=2*n+16:=by omega
    rw [←Nat.add_mul,←Nat.add_mul,e]]
  omega

end TwoTapes.Physical.Preparation
