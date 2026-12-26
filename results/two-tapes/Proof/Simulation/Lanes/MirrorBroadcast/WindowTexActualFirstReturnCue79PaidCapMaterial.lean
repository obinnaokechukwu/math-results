module
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual new 79-mode return's measured bill, with every
new cue sweep and fresh cap tick explicit. The mirror author is
on an already paid cap row and adds no tick. This scalar lemma
does not assert any physical run. -/
theorem texActualFirstReturnCue79PaidCapMaterial (k s e m L : Nat)
    (mp : 0<m) (hm : m≤L) (he : e≤m) (hs : s≤L)
    (Bp Bc : Int)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((k+2)*m)) :
    let stationN:=4*L+1
    let center:=2*L
    let d:=2*m
    let n:=2*d+1
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let localPaid:=1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid))
    capPaid+localPaid≤(k+70)*L := by
  intro stationN center d n Dleft Dhigh capPaid stagePaid destPaid homePaid localPaid
  have kp : k*m≤k*L := Nat.mul_le_mul_left k hm
  have Lp : 0<L := by omega
  have dist : (Bc-2-Bp).toNat=s+4*L+(k+2)*m-1 := by
    have coord : Bc-2-Bp=Int.ofNat (s+4*L+(k+2)*m-1) := by
      rw [layout]
      have nonneg : 1≤s+4*L+(k+2)*m := by omega
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_sub nonneg]
      omega
    exact (congrArg Int.toNat coord).trans (Int.toNat_natCast _)
  have homeDist : (Dhigh-Bp).toNat=s+2*L+2*m := by
    have coord : Dhigh-Bp=Int.ofNat (s+2*L+2*m) := by
      dsimp [Dhigh,Dleft,center,d]
      omega
    exact (congrArg Int.toNat coord).trans (Int.toNat_natCast _)
  have kExpand : (k+2)*m=k*m+2*m := Nat.add_mul k 2 m
  have priceExpand : (k+70)*L=k*L+70*L := Nat.add_mul k 70 L
  have stageBound : (if e=0 then 1 else e)≤m := by
    by_cases zero : e=0
    · rw [ite_eq_left zero]
      omega
    · rw [ite_eq_right zero]
      exact he
  have reverseBound : (if e=0 then 0 else 1+e)≤1+m := by
    by_cases zero : e=0
    · rw [ite_eq_left zero]
      omega
    · rw [ite_eq_right zero]
      omega
  change (2+m+(m+m+2))+ (1+(((if e=0 then 1 else e)+n+n)+(if e=0 then 0 else 1+e)+
    ((((2+((Bc-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n))+n+(n+((Dhigh-Bp).toNat+1)+s))))≤_
  rw [dist,homeDist,kExpand,priceExpand]
  dsimp [n,d,stationN,center]
  omega

end TwoTapes.Physical.Preparation
