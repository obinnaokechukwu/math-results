module
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule

/-- Sum parent-only prices of actual causal slot data. In a wholly
successful frame each subsequent moving slot is paid on its width m,
and the final writeback is charged once. Once a physically detected
failure occurred the original bound allows slots*L, covering every
actual subsequent late direct or failure/reanchor slot. Strict child
clocks are deliberately excluded. -/
theorem texActualMeasuredCausalParentTariffSumMaterial
    {Report Reply:Type}
    (k K blocks startupConstant slots L m openingPaid:Nat) (failed:Bool)
    (slotsTwo:2≤slots) (width:slots*m=L)
    (data:Nat→TexActualCausalFrameSlotDatumMaterial Report Reply) :
    let first:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let moving:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let ending:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let late:=5*K+150+6*(blocks+2)+56*k
    let slotPaid:=fun j=>(data j).prePaid+2+(data j).postPaid
    openingPaid+slotPaid 0≤(startupConstant+first+(if failed then ending else 0))*L →
    (∀ j,0<j → j<slots → slotPaid j≤
      if failed then (moving+ending+late)*L
      else moving*m+(if j+1=slots then ending*L else 0)) →
    openingPaid+clockSum slotPaid slots≤
      texOriginalActualFixedGlobalPrice k K blocks startupConstant*(L+if failed then slots*L else 0) :=by
  intro first moving ending late slotPaid firstBound otherBound
  let total:=startupConstant+first+moving+ending+late
  have price:total≤texOriginalActualFixedGlobalPrice k K blocks startupConstant:=
    (texOriginalActualFixedGlobalPriceCoversBills k K blocks startupConstant).2.2
  cases failed with
  | false =>
    change openingPaid+slotPaid 0≤(startupConstant+first+0)*L at firstBound
    rw [Nat.add_zero] at firstBound
    change (∀ j,0<j → j<slots → slotPaid j≤moving*m+(if j+1=slots then ending*L else 0)) at otherBound
    change openingPaid+clockSum slotPaid slots≤texOriginalActualFixedGlobalPrice k K blocks startupConstant*(L+0)
    rw [Nat.add_zero]
    have partialCount (n:Nat)(pos:0<n)(le:n≤slots):
        openingPaid+clockSum slotPaid n≤(startupConstant+first)*L+moving*(n*m)+(if n=slots then ending*L else 0):=by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases firstSlot:n=0
        · subst n
          have neq:1≠slots:=by omega
          simp only [clockSum,Nat.zero_add,ite_eq_right neq,Nat.add_zero]
          exact Nat.le_trans firstBound (Nat.le_add_right _ _)
        · have prev:=ih (by omega) (by omega)
          have notEnd:n≠slots:=by omega
          rw [ite_eq_right notEnd,Nat.add_zero] at prev
          have edge:=otherBound n (by omega) (by omega)
          have bill:openingPaid+clockSum slotPaid (n+1)≤
              (startupConstant+first)*L+moving*(n*m)+(moving*m+(if n+1=slots then ending*L else 0)):=by
            rw [clockSum,←Nat.add_assoc]
            exact Nat.add_le_add prev edge
          calc
            _≤_:=bill
            _=_:=by rw [Nat.succ_mul,Nat.mul_add]; omega
    have h:=partialCount slots (by omega) le_rfl
    rw [width,ite_eq_left rfl] at h
    have bound:openingPaid+clockSum slotPaid slots≤total*L:=by
      calc
        _≤(startupConstant+first)*L+moving*L+ending*L:=h
        _≤total*L:=by
          dsimp [total]
          simp only [Nat.add_mul]
          omega
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ price)
  | true =>
    change openingPaid+slotPaid 0≤(startupConstant+first+ending)*L at firstBound
    change (∀ j,0<j → j<slots → slotPaid j≤(moving+ending+late)*L) at otherBound
    change openingPaid+clockSum slotPaid slots≤texOriginalActualFixedGlobalPrice k K blocks startupConstant*(L+slots*L)
    have firstTotal:openingPaid+slotPaid 0≤total*L:=Nat.le_trans firstBound
      (Nat.mul_le_mul_right L (by dsimp [total]; omega))
    have edgeTotal (j:Nat)(pos:0<j)(live:j<slots):slotPaid j≤total*L:=
      Nat.le_trans (otherBound j pos live) (Nat.mul_le_mul_right L (by dsimp [total]; omega))
    have partialCount (n:Nat)(pos:0<n)(le:n≤slots):openingPaid+clockSum slotPaid n≤n*(total*L):=by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h:n=0
        · subst n
          simp only [clockSum,Nat.zero_add,Nat.one_mul]
          exact firstTotal
        · have prev:=ih (by omega) (by omega)
          have edge:=edgeTotal n (by omega) (by omega)
          rw [clockSum,Nat.succ_mul]
          omega
    have bill:=partialCount slots (by omega) le_rfl
    have bound:openingPaid+clockSum slotPaid slots≤total*(L+slots*L):=by
      calc
        _≤slots*(total*L):=bill
        _≤total*L+slots*(total*L):=Nat.le_add_left _ _
        _=_:=by ring
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ price)
end TwoTapes.Physical.Preparation
