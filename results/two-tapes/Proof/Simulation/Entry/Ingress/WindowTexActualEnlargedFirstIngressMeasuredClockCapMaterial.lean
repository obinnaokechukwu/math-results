module
public import WindowTexOriginalActualFixedGlobalPriceFromMeasuredBills
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualEnlargedIngressLaneSumCap {k : Nat} (f : Fin k→Nat) (C : Nat)
    (h : ∀ i,f i≤C) : (List.ofFn f).sum≤k*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul]
    have rest:=ih (fun i=>f i.succ) (fun i=>h i.succ)
    have first:=h 0
    omega

/-- Exact scalar invoice of the actual first-direct local stage,
one actual physical choice row, and selected positive35/zero13
physical branch. The table mode counts are not used as elapsed
time. The literal original measured mirror and corridor distances,
per-lane window center costs, deposit and return clocks appear
below. This bounds this one first-direct sub-bill, not the later
writeback, moving, or strict recursive child Work. -/
theorem texActualEnlargedFirstIngressMeasuredClockCapMaterial (k blocks L m s e : Nat)
    (Bp Bc D : Int) (center : Fin k→Nat)
    (Lpos : 0<L) (mCap : m≤L) (sCap : s≤L) (eCap : e≤L)
    (right : ∀ j,center j+2*m≤4*L)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (atD : D=Bp+Int.ofNat s) :
    let len:=((Bc-2)-Bp).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=len+(stageCut+(List.ofFn bill).sum)
    let pTime:=(s+1)+(e+(e+e))+s
    let aTime:=((Bc-1)-D).toNat+1+1
    let branchPaid:=pTime+aTime+(e+(e+e)+2+e)
    let tail:=n+(n+n+(e+e))
    let posPaid:=branchPaid+tail
    let zeroPaid:=(aTime+11)+2
    stagePaid+1+posPaid≤(24*k+3*blocks+70)*L ∧
    stagePaid+1+zeroPaid≤(24*k+3*blocks+70)*L := by
  intro len stageCut n bill stagePaid pTime aTime branchPaid tail posPaid zeroPaid
  have one : 1≤L := Lpos
  have band : (blocks+2)*m≤blocks*L+2*L := calc
    (blocks+2)*m≤(blocks+2)*L := Nat.mul_le_mul_left (blocks+2) mCap
    _=blocks*L+2*L := Nat.add_mul blocks 2 L
  have firstDistance : ((Bc-2)-Bp).toNat≤s+4*L+1+(blocks+2)*m := by
    apply Int.toNat_le.mpr
    rw [layout]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have branchDistance : ((Bc-1)-D).toNat≤4*L+1+(blocks+2)*m := by
    apply Int.toNat_le.mpr
    rw [layout,atD]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have lenBound : len≤blocks*L+9*L := by
    change ((Bc-2)-Bp).toNat+1≤blocks*L+9*L
    omega
  have cutBound : stageCut≤blocks*L+22*L := by
    change (1+(4*m+2))+((4*m+1)+(len+s))≤blocks*L+22*L
    omega
  have lane (j : Fin k) : bill j≤24*L := by
    have h:=right j
    change center j+1+4*m+(4*m+1)+(4*m+1)+(s+center j+2*m+1+s)≤24*L
    omega
  have total : (List.ofFn bill).sum≤24*k*L := calc
    (List.ofFn bill).sum≤k*(24*L) := texActualEnlargedIngressLaneSumCap bill (24*L) lane
    _=24*k*L := by ac_rfl
  have factor : 24*k*L=24*(k*L) := Nat.mul_assoc _ _ _
  have stageBound : stagePaid≤24*(k*L)+2*(blocks*L)+31*L := by
    change len+(stageCut+(List.ofFn bill).sum)≤24*(k*L)+2*(blocks*L)+31*L
    rw [factor] at total
    omega
  have aBound : aTime≤blocks*L+9*L := by
    change ((Bc-1)-D).toNat+1+1≤blocks*L+9*L
    omega
  have pBound : pTime≤6*L := by
    change (s+1)+(e+(e+e))+s≤6*L
    omega
  have tailBound : tail≤17*L := by
    change (4*m+1)+((4*m+1)+(4*m+1)+(e+e))≤17*L
    omega
  have branchBound : branchPaid≤blocks*L+21*L := by
    change pTime+aTime+(e+(e+e)+2+e)≤blocks*L+21*L
    omega
  have positiveBound : posPaid≤blocks*L+38*L := by
    change branchPaid+tail≤blocks*L+38*L
    omega
  have zeroBound : zeroPaid≤blocks*L+22*L := by
    change (aTime+11)+2≤blocks*L+22*L
    omega
  have target : (24*k+3*blocks+70)*L=24*(k*L)+3*(blocks*L)+70*L := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 24 k L,Nat.mul_assoc 3 blocks L]
  rw [target]
  exact ⟨by omega,by omega⟩

end TwoTapes.Physical.Preparation
