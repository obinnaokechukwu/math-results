module
public import WindowTexActualAllMovingWritebackPrefixMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact price of the actual lane51 emitted/retained writeback.
Both trail and the reached emitted edge are in the original measured
stationary interval. There are at most L/m slots, and the single lane
uses the literal n emitted slots and final retained stage. No guessed
emitted count or signed distance is substituted. -/
theorem texActualMovingWritebackLanePaidCapMaterial
    (k j m K L n:Nat) (A1 D0 W trail:Int) (reverse:Bool) (counts:Nat→Nat)
    (mp:0<m) (mL:m≤L) (lane:j<k)
    (slots:(1+n)*m≤L)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (trailLow:D0≤trail) (trailHigh:trail≤D0+Int.ofNat (4*L))
    (edgeLow:D0≤texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n))
    (edgeHigh:texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)≤D0+Int.ofNat (4*L)) :
    texOriginalActualMovingWritebackLanePaid j m K L n A1 D0 W trail reverse counts≤
      (102+3*K+2*k)*L := by
  let edgeAt:=texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)
  have Lpos:0<L:=mp.trans_le mL
  have sEq : W+Int.ofNat (8*m+1+j)-W=Int.ofNat (8*m+1+j):=by omega
  have sDist:(W+Int.ofNat (8*m+1+j)-W).toNat=8*m+1+j:=(congrArg Int.toNat sEq).trans (Int.toNat_natCast _)
  have aEq:A1+Int.ofNat ((1+n)*(K*m))-A1=Int.ofNat ((1+n)*(K*m)):=by omega
  have aDist:(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat=(1+n)*(K*m):=(congrArg Int.toNat aEq).trans (Int.toNat_natCast _)
  have tNonneg:0≤trail-D0:=by omega
  have tBound:trail-D0≤Int.ofNat (4*L):=by omega
  have tCast:Int.ofNat ((trail-D0).toNat)≤Int.ofNat (4*L):=calc
    _=trail-D0:=Int.toNat_of_nonneg tNonneg
    _≤_:=tBound
  have tDist:(trail-D0).toNat≤4*L:=Int.ofNat_le.mp tCast
  have eNonneg:0≤W-(edgeAt+1):=by omega
  have eBound:W-(edgeAt+1)≤Int.ofNat (4*L):=by omega
  have eCast:Int.ofNat ((W-(edgeAt+1)).toNat)≤Int.ofNat (4*L):=calc
    _=W-(edgeAt+1):=Int.toNat_of_nonneg eNonneg
    _≤_:=eBound
  have eDist:(W-(edgeAt+1)).toNat≤4*L:=Int.ofNat_le.mp eCast
  have rNonneg:0≤D0+Int.ofNat (4*L)-edgeAt:=by omega
  have rDist:(D0+Int.ofNat (4*L)-edgeAt).toNat≤4*L:=Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg rNonneg]; omega)
  have nm:n*m≤L:=(Nat.mul_le_mul_right m (by omega : n≤1+n)).trans slots
  have nL:n≤L:=by
    have h:=Nat.mul_le_mul_left n (show 1≤m by omega)
    rw [Nat.mul_one] at h
    exact h.trans nm
  have aCap:(1+n)*(K*m)≤K*L:=calc
    _=K*((1+n)*m):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left K slots
  have emitK:n*(K*m)≤K*L:=calc
    _=K*(n*m):=by ac_rfl
    _≤_:=Nat.mul_le_mul_left K nm
  have emitN:n*3≤3*L:=by rw [Nat.mul_comm n 3]; exact Nat.mul_le_mul_left 3 nL
  have emitCap:n*(K*m+3)≤K*L+3*L:=by rw [Nat.mul_add]; omega
  have KmCap:K*m≤K*L:=Nat.mul_le_mul_left K mL
  have jCap:j≤k*L:=by
    have h:=Nat.mul_le_mul_left k (show 1≤L by omega)
    rw [Nat.mul_one] at h
    exact lane.le.trans h
  unfold texOriginalActualMovingWritebackLanePaid
  dsimp only
  rw [sDist,aDist]
  have edge1:(W-(texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)+1)).toNat≤4*L:=eDist
  have edge2:(D0+Int.ofNat (4*L)-texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)).toNat≤4*L:=rDist
  simp only [Nat.add_mul] at aCap
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

/-- Sum precisely the existing measured all-lane clock; the fill
branch beyond k is never charged for a real lane. -/
theorem texActualMovingWritebackAllLanePaidCapMaterial
    (k m K L n:Nat) (A1 D0 W:Int) (trail:Fin k→Int)
    (reverse:Fin k→Bool) (counts:Fin k→Nat→Nat)
    (mp:0<m) (mL:m≤L) (slots:(1+n)*m≤L)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (inside:∀ lane:Fin k,∀ d≤texOriginalActualEmittedCount (counts lane) n+6*m,
      D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L)) :
    let cost:=fun lane:Fin k=>texOriginalActualMovingWritebackLanePaid lane.val m K L n A1 D0 W (trail lane) (reverse lane) (counts lane)
    texActualLaneClockMaterial cost k≤k*((102+3*K+2*k)*L) := by
  intro cost
  have one (lane:Fin k):cost lane≤(102+3*K+2*k)*L:=by
    have start:=inside lane 0 (Nat.zero_le _)
    have edge:=inside lane (texOriginalActualEmittedCount (counts lane) n) (Nat.le_add_right _ _)
    have zeroAt:texWindowTemplateBAddress (reverse lane) (trail lane) 0=trail lane:=by
      cases reverse lane <;> simp [texWindowTemplateBAddress]
    rw [zeroAt] at start
    exact texActualMovingWritebackLanePaidCapMaterial k lane.val m K L n A1 D0 W (trail lane) (reverse lane) (counts lane)
      mp mL lane.isLt slots layout start.1 start.2 edge.1 edge.2
  have bound (i:Nat)(hi:i≤k):texActualLaneClockMaterial cost i≤i*((102+3*K+2*k)*L):=by
    induction i with
    | zero => simp only [texActualLaneClockMaterial,Nat.zero_mul]; exact Nat.le_refl 0
    | succ i ih =>
      have live:i<k:=by omega
      rw [texActualLaneClockMaterial,dite_eq_left live,Nat.succ_mul]
      exact Nat.add_le_add (ih live.le) (one ⟨i,live⟩)
  exact bound k le_rfl

end TwoTapes.Physical.Preparation
