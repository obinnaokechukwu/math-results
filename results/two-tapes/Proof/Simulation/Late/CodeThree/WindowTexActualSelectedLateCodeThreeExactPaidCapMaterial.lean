module
public import WindowTexActualEnlargedAllLaneFirstTariffMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualLateCodeThreeListCapMaterial (f:List Nat) (C:Nat)
    (h:∀ n∈f,n≤C):f.sum≤f.length*C := by
  induction f with
  | nil=>simp
  | cons a tail ih=>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have rest:=ih (fun i inTail=>h i (by simp [inTail]))
    have first:=h a (by simp)
    omega

/-- Exact measured all-lane code3 writer: each real restored center
satisfies the true 2m clearance, giving the stationary radius 4L
charge. This is a bound on the literal List.ofFn clock, not a
supplied independent per-lane tariff. -/
theorem texActualSelectedLateCodeThreeWriterPaidCapMaterial (k m L s:Nat)
    (center:Fin k→Nat) (right:∀ j,center j+2*m≤4*L) :
    let n:=4*m+1
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    (List.ofFn bill).sum≤k*(8*L+10*m+2*s+4) := by
  intro n bill
  have cap (paid:Nat) (member:paid∈List.ofFn bill):paid≤8*L+10*m+2*s+4 := by
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    rw [←eq]
    have room:=right i
    dsimp [bill,n]
    omega
  have h:=texActualLateCodeThreeListCapMaterial (List.ofFn bill) (8*L+10*m+2*s+4) cap
  simpa only [List.length_ofFn] using h

/-- Exact code3 prepare+choice+positive/zero readback and stationary
writer clock; the zero case is the literal e=0 specialization.
The actual D-start branch clock and next short are kept separate.
No old ALo-start cost is used for the returned record path. -/
theorem texActualSelectedLateCodeThreeExactPaidCapMaterial (k blocks K m L s e dist:Nat)
    (center:Fin k→Nat) (right:∀ j,center j+2*m≤4*L)
    (distance:dist≤s+4*L+(blocks+2)*m) :
    let n:=4*m+1
    let prep:=(K*m+K*m+2)+(4*m+2)
    let read:=((((4*m+1)+2)+e)+(4*m+1))+(((4*m+1)+(e+1))+1+(dist+1+s))
    let bill:=fun j:Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    prep+1+(read+(List.ofFn bill).sum)≤
      2*(K*m)+16*m+13+2*e+(s+4*L+(blocks+2)*m)+s+k*(8*L+10*m+2*s+4) := by
  intro n prep read bill
  have sumCap:=texActualSelectedLateCodeThreeWriterPaidCapMaterial k m L s center right
  change (List.ofFn bill).sum≤k*(8*L+10*m+2*s+4) at sumCap
  dsimp [prep,read]
  omega

/-- The actual physical D→right guide→ALo clock is the measured
original two seeks and two counter passes. The arithmetic-high
geometry supplies the second seek length, independently of the
stationary start. -/
theorem texActualSelectedLateCodeThreeDStartBranchPaidMaterial (D Bc ALo:Int) (u:Nat)
    (up:0<u) (_span:D≤Bc-1) (high:ALo+Int.ofNat (u-1)=Bc-2) :
    ((Bc-1)-D).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u=
      ((Bc-1)-D).toNat+2+3*u := by
  have eq:(Bc-1)-1-ALo=Int.ofNat (u-1) := by omega
  rw [eq,show (Int.ofNat (u-1)).toNat=u-1 from Int.toNat_natCast _]
  omega

end TwoTapes.Physical.Preparation
