module
public import WindowTexLiteralAllocatorScaleCost
public import WindowTexActualMovingReturnRawInletAddressBoundsMaterial
public import WindowTexOriginalActualShiftPrefixChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual enlarged W corridor separates the saved strip and
all lane-sign cells from the arithmetic and short ruler. These are
physical address facts, independent of the contents at those cells. -/
theorem texActualMovingSuccessCorridorCoordinatesMaterial (k m u:Nat)(W:Int)(mp:0<m)(up:0<u)(uCap:u≤2*m):
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    let B0:=W+Int.ofNat ((k+10+1)*m-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let H:=W+Int.ofNat (6*m)
    B0+Int.ofNat (m-1)=Bc-2 ∧
    (∀ i<m,H<B0+Int.ofNat i∧B0+Int.ofNat i<Bc) ∧
    (∀ i<u,H<ALo+Int.ofNat i∧ALo+Int.ofNat i<Bc) ∧
    W+Int.ofNat (8*m)<ALo ∧
    (∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)<ALo) ∧
    W+Int.ofNat (8*m)<Bc ∧
    (∀ i<m,signedRulerAddress (Bc-2) .left i=B0+Int.ofNat (m-1-i)) :=by
  intro Bc B0 ALo H
  have prod:0<(k+10+1)*m:=Nat.mul_pos (Nat.succ_pos _) mp
  have eq:(k+10+2)*m=(k+10+1)*m+m:=by rw [show k+10+2=k+10+1+1 by omega,Nat.add_mul,Nat.one_mul]
  have b0Sub:Int.ofNat ((k+10+1)*m-1)=Int.ofNat ((k+10+1)*m)-1:=Int.ofNat_sub (Nat.succ_le_of_lt prod)
  have mSub:Int.ofNat (m-1)=Int.ofNat m-1:=Int.ofNat_sub (Nat.succ_le_of_lt mp)
  have high:B0+Int.ofNat (m-1)=Bc-2:=by
    dsimp only [B0,Bc]
    rw [eq,b0Sub,mSub]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have lower: (k+10+1)*m≥11*m:=Nat.mul_le_mul_right _ (by omega)
  have kBound:k≤k*m:=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤m by omega)
  have expanded:(k+10+2)*m=k*m+12*m:=by rw [show k+10+2=k+12 by omega,Nat.add_mul]
  have headroom:8*m+k+(u-1)+3≤(k+10+2)*m:=by rw [expanded]; omega
  have span:Int.ofNat (8*m+k+(u-1)+3)≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr headroom
  have span':Int.ofNat (8*m)+Int.ofNat k+Int.ofNat (u-1)+3≤Int.ofNat ((k+10+2)*m):=by
    have c1:Int.ofNat (8*m+k+(u-1)+3)=Int.ofNat (8*m)+Int.ofNat k+Int.ofNat (u-1)+3:=by
      calc
        _=Int.ofNat (8*m+k+(u-1))+3:=(Int.ofNat_add_ofNat _ _).symm
        _=Int.ofNat (8*m+k)+Int.ofNat (u-1)+3:=congrArg (fun z:Int=>z+3) (Int.ofNat_add_ofNat _ _).symm
        _=Int.ofNat (8*m)+Int.ofNat k+Int.ofNat (u-1)+3:=by rw [show Int.ofNat (8*m+k)=Int.ofNat (8*m)+Int.ofNat k from (Int.ofNat_add_ofNat _ _).symm]
    rw [c1] at span
    exact span
  have boundAll:=texActualMovingReturnRawInletAddressBoundsMaterial k m u W mp up
  have hSmall:H<B0:=by
    dsimp only [H,B0]
    rw [b0Sub]
    have h:Int.ofNat (11*m)≤Int.ofNat ((k+10+1)*m):=Int.ofNat_le.mpr lower
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h ⊢
    omega
  have k0:0≤Int.ofNat k:=Int.ofNat_le.mpr (Nat.zero_le _)
  have wBelow:W+Int.ofNat (8*m)<ALo:=by
    dsimp only [ALo,Bc] at *
    omega
  have hArith:H<ALo:=
    (Int.add_le_add_left (Int.ofNat_le.mpr (show 6*m≤8*m by omega)) W).trans_lt wBelow
  refine ⟨high,?_,?_,wBelow,?_,?_,?_⟩
  · intro i hi
    exact ⟨hSmall.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))),(boundAll.1 i hi).trans (by omega)⟩
  · intro i hi
    exact ⟨hArith.trans_le (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))),(boundAll.2 i hi).trans (by omega)⟩
  · intro l
    have c:Int.ofNat l.val<Int.ofNat k:=Int.ofNat_lt.mpr l.isLt
    have addr:Int.ofNat (8*m+1+l.val)=Int.ofNat (8*m)+1+Int.ofNat l.val:=by
      calc
        _=Int.ofNat (8*m+1)+Int.ofNat l.val:=(Int.ofNat_add_ofNat _ _).symm
        _=Int.ofNat (8*m)+1+Int.ofNat l.val:=congrArg (fun z:Int=>z+Int.ofNat l.val) (Int.ofNat_add_ofNat _ _).symm
    rw [addr]
    dsimp only [ALo,Bc]
    omega
  · dsimp only [ALo] at wBelow
    have nn:0≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  · intro i hi
    unfold signedRulerAddress Motion.delta
    have sub:Int.ofNat (m-1-i)=Int.ofNat (m-1)-Int.ofNat i:=Int.ofNat_sub (by omega)
    rw [sub]
    simp only [Int.neg_mul,Int.one_mul]
    omega

end TwoTapes.Physical.Preparation
