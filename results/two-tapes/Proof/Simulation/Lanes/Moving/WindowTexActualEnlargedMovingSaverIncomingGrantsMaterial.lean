module
public import WindowTexActualEnlargedFirstMovingReadyGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- True parent writable rectangles give the entire physical moving
saved strip, sign reads, incoming window and A slot grants. Logical k
and physical reserving k+10 are deliberately separate. -/
theorem texActualEnlargedMovingSaverIncomingGrantsMaterial
    (s k K:Nat) (positive:0<s) (Kroom:8≤K) (A1 Bp:Int)
    (ownsA ownsB writesA writesB:Int → Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let A2:=A1+Int.ofNat (K*m)
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+10+15)*L) → ownsB z∧writesB z) →
    0<m ∧ 2*m≤L ∧
    (∀ i≤4*m,ownsA (A2+Int.ofNat i)∧writesA (A2+Int.ofNat i)) ∧
    (∀ z,W≤z → z≤Bc-1 → ownsB z∧writesB z) ∧
    (∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)≤Bc-1) ∧
    W+Int.ofNat (8*m)≤Bc-1 :=by
  intro L m A2 W Bc aRect bRect
  have prep:=texActualEnlargedFirstMovingReadyGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have mp:0<m:=prep.1
  have fit:2*m≤L:=by
    have up:0<texShortScale s:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
    have split:texShortExponent s+texShortScale s=s:=by
      unfold texShortExponent
      exact Nat.sub_add_cancel (Nat.min_le_left _ _)
    have power:L=m*2^texShortScale s:=by
      change 2^s=2^texShortExponent s*2^texShortScale s
      rw [←Nat.pow_add,split]
    have bound:2≤2^texShortScale s:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤texShortScale s by omega)
    rw [power]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left m bound
  have aLease : ∀ i≤4*m,ownsA (A2+Int.ofNat i)∧writesA (A2+Int.ofNat i):=prep.2.2.2.1
  have bFit: s+4*L+1+(k+10+2)*m≤(k+10+15)*L:=by
    have sL:s≤L:=Nat.le_of_lt Nat.lt_two_pow_self
    have mL:m≤L:=by omega
    have mul:=Nat.mul_le_mul_left (k+10+2) mL
    have wide:(k+10+15)*L=(k+10+2)*L+13*L:=by
      rw [show k+10+15=k+10+2+13 by omega,Nat.add_mul]
    omega
  have fullB (z:Int)(lo:W≤z)(hi:z≤Bc-1):ownsB z∧writesB z:=by
    have below:Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)≤Bp+Int.ofNat ((k+10+15)*L):=by
      have cast:Int.ofNat (s+4*L+1+(k+10+2)*m)≤Int.ofNat ((k+10+15)*L):=Int.ofNat_le.mpr bFit
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast ⊢
      omega
    have start:Bp≤W:=by
      have first : Bp≤Bp+Int.ofNat s:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      have second : Bp+Int.ofNat s≤W:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      exact first.trans second
    have hlt : z<Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m):=by
      change z≤Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+10+2)*m)-1 at hi
      omega
    exact bRect z (start.trans lo) (hlt.trans_le below)
  have space (l:Fin k):8*m+1+l.val+1≤(k+10+2)*m:=by
    have mul:k≤k*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤m by omega)
    have expand:(k+10+2)*m=k*m+12*m:=by rw [show k+10+2=k+12 by omega,Nat.add_mul]
    omega
  have signFit (l:Fin k):W+Int.ofNat (8*m+1+l.val)≤Bc-1:=by
    have cast:Int.ofNat (8*m+1+l.val+1)≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr (space l)
    dsimp only [Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast ⊢
    omega
  have saved:W+Int.ofNat (8*m)≤Bc-1:=by
    have bound:8*m+1≤(k+10+2)*m:=by
      have h:12*m≤(k+10+2)*m:=Nat.mul_le_mul_right m (by omega)
      omega
    have cast:Int.ofNat (8*m+1)≤Int.ofNat ((k+10+2)*m):=Int.ofNat_le.mpr bound
    dsimp only [Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast ⊢
    omega
  exact ⟨mp,fit,aLease,fullB,signFit,saved⟩

end TwoTapes.Physical.Preparation
