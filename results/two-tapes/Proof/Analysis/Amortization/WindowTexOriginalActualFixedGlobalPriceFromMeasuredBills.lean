module
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One fixed universal physical price. The startup coefficient
must be proved for the genuine positive startup, independently of
the exponent; the other coefficients are the literal measured
first, moving, once writeback/failed entry and late-direct caps.
The 13-unit and verified outer epoch boundary price are included
explicitly, not absorbed in an unspecified induction constant. -/
def texOriginalActualFixedGlobalPrice (k K blocks startupConstant:Nat):Nat:=
  startupConstant+
  (7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k))+
  (8*blocks+3*K+122+k*(221+2*blocks+4*k))+
  (5*blocks+4*K+86+k*(102+3*K+2*k))+
  (5*K+150+6*(blocks+2)+56*k)+13+(180+70*k)

theorem texOriginalActualFixedGlobalPriceCoversBills (k K blocks startupConstant:Nat):
    13≤texOriginalActualFixedGlobalPrice k K blocks startupConstant∧
    180+70*k≤texOriginalActualFixedGlobalPrice k K blocks startupConstant∧
    startupConstant+
      (7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k))+
      (8*blocks+3*K+122+k*(221+2*blocks+4*k))+
      (5*blocks+4*K+86+k*(102+3*K+2*k))+
      (5*K+150+6*(blocks+2)+56*k)≤texOriginalActualFixedGlobalPrice k K blocks startupConstant :=by
  unfold texOriginalActualFixedGlobalPrice
  omega

/-- The actual complete positive family has its measured parent-only
bound from those exact phase constants. Its strict children have
used the very same fixed price at smaller exponents. The root
boundary is paid outside this frame and is not counted here again. -/
theorem texOriginalActualFixedGlobalPriceOfMeasuredPositiveFrame
    (k K blocks startupConstant L b paid:Nat) (failed:Bool)
    (actualParent:paid≤
      (startupConstant+
        (7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k))+
        (8*blocks+3*K+122+k*(221+2*blocks+4*k))+
        (5*blocks+4*K+86+k*(102+3*K+2*k))+
        (5*K+150+6*(blocks+2)+56*k))*(L+if failed then b*L else 0)) :
    paid≤texOriginalActualFixedGlobalPrice k K blocks startupConstant*(L+if failed then b*L else 0) :=
  Nat.le_trans actualParent (Nat.mul_le_mul_right _ (texOriginalActualFixedGlobalPriceCoversBills k K blocks startupConstant).2.2)

end TwoTapes.Physical.Preparation
