module
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact original dyadic scale and actual initialized parent
corridor give the scalar distance grants used by late direct price.
The writer head is the actual measured one, inside the parent A
rectangle; no additional seek length is assumed. -/
theorem texActualLatePositiveMeasuredGeometryTariffMaterial
    (blocks K L m s e u:Nat) (A1 Bp Bc ALo writerHead:Int)
    (parentScale:L=2^s) (childScale:m=2^e) (strict:e<s)
    (uFit:u≤2*m) (_up:0<u)
    (layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (span:Bp+Int.ofNat s≤Bc-1) (parentSpan:Bp≤Bc-2)
    (high:ALo+Int.ofNat (u-1)=Bc-2) (arithRange:Bp≤ALo)
    (writerRange:A1≤writerHead ∧ writerHead≤A1+Int.ofNat (K*L)) :
    let dist:=(Bc-2-Bp).toNat
    let aDist:=((Bc-1)-(Bp+Int.ofNat s)).toNat
    let homeA:=(writerHead-A1).toNat
    let homeB:=(ALo-Bp).toNat
    0<m ∧ 2≤L ∧ m≤L ∧ u≤L ∧ s≤L ∧ e≤L ∧
    dist≤s+4*L+(blocks+2)*m ∧ aDist≤4*L+(blocks+2)*m ∧
    homeA≤K*L ∧ homeB≤s+4*L+(blocks+2)*m := by
  intro dist aDist homeA homeB
  have mp:0<m:=by rw [childScale]; exact Nat.two_pow_pos _
  have twice:2*m≤L:=calc
    _=2^(e+1):=by rw [childScale,Nat.pow_succ,Nat.mul_comm]
    _≤2^s:=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    _=L:=parentScale.symm
  have sL:s≤L:=by rw [parentScale]; exact Nat.le_of_lt Nat.lt_two_pow_self
  have distCast:Int.ofNat dist=Bc-2-Bp:=Int.toNat_of_nonneg (by omega)
  have adistCast:Int.ofNat aDist=(Bc-1)-(Bp+Int.ofNat s):=Int.toNat_of_nonneg (by omega)
  have homeACast:Int.ofNat homeA=writerHead-A1:=Int.toNat_of_nonneg (by omega)
  have homeBCast:Int.ofNat homeB=ALo-Bp:=Int.toNat_of_nonneg (by omega)
  have highNonneg:0≤Int.ofNat (u-1):=Int.natCast_nonneg _
  have dBound:Int.ofNat dist≤Int.ofNat (s+4*L+(blocks+2)*m):=by
    rw [distCast,layout]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
    omega
  have aBound:Int.ofNat aDist≤Int.ofNat (4*L+(blocks+2)*m):=by
    rw [adistCast,layout]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
    omega
  have aaBound:Int.ofNat homeA≤Int.ofNat (K*L):=by rw [homeACast]; omega
  have bbBound:Int.ofNat homeB≤Int.ofNat (s+4*L+(blocks+2)*m):=by
    rw [homeBCast]
    have upper:ALo≤Bc-2:=by omega
    have h:=layout
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at h ⊢
    omega
  exact ⟨mp,by omega,by omega,by omega,sL,by omega,
    Int.ofNat_le.mp dBound,Int.ofNat_le.mp aBound,Int.ofNat_le.mp aaBound,Int.ofNat_le.mp bbBound⟩

end TwoTapes.Physical.Preparation
