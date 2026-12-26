module
public import WindowTexOriginalActualRetainedParkedBReverse
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Final parent home after the actual last decision at A1/W-high.
Read only the actual inner two-sided Bp guide, never a logical mark
or a stale outer guide. The entire scanned corridor is left of the
other marker at Bc−1. The parent header and all logical words are
unchanged. -/
def texOriginalActualMovingLastHomeTable {a b : Nat} (parentHome : Fin b → Bool) : Table 2 a b :=
  taggedSeekTable .b .reverse (fun _ : Fin a=>false) parentHome

def texOriginalActualMovingLastHomeStop : Fin 2 := 1

theorem texOriginalActualMovingLastHome {a b : Nat}
    (parentHome : Fin b → Bool) (c : Configuration 2 a b) (entry:c.state=0)
    (A1 Bp Bc W : Int) (L m s : Nat)
    (atA:c.headA=A1) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1)
    (inside:W+Int.ofNat (6*m)<Bc-1)
    (chart:∀z,Bp≤z → z≤Bc-2 → parentHome (c.tapeB z)=decide (z=Bp))
    (ownsA ownsB:Int → Prop) (park:ownsA A1)
    (lease:∀z,Bp≤z → z≤Bc-2 → ownsB z) :
    let T:=texOriginalActualMovingLastHomeTable (a:=a) parentHome
    let paid:=s+4*L+1+6*m+1
    ReadOnlyBankRun T c paid texOriginalActualMovingLastHomeStop A1 Bp ownsA ownsB := by
  intro T paid
  have low:Bp≤c.headB:=by
    rw [atB,layout]
    have hs : 0≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le _)
    have hL : 0≤Int.ofNat (4*L) := Int.ofNat_le.mpr (Nat.zero_le _)
    have hm : 0≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have high:c.headB≤Bc-2:=by rw [atB]; omega
  have p:=texOriginalActualRetainedParkedBReverse parentHome c entry Bp low
    (fun z lo hi=>chart z lo (hi.trans high)) ownsA ownsB (atA.symm ▸ park)
    (fun z lo hi=>lease z lo (hi.trans high))
  have cast:(c.headB-Bp).toNat= s+4*L+1+6*m:=by
    rw [atB,layout]
    have castPay : Int.ofNat (s+4*L+1+6*m)=Int.ofNat s+Int.ofNat (4*L)+1+Int.ofNat (6*m) := by
      rw [show Int.ofNat (s+4*L+1+6*m)=Int.ofNat (s+4*L+1)+Int.ofNat (6*m) from (Int.ofNat_add_ofNat _ _).symm,
        show Int.ofNat (s+4*L+1)=Int.ofNat (s+4*L)+1 from (Int.ofNat_add_ofNat _ 1).symm,
        show Int.ofNat (s+4*L)=Int.ofNat s+Int.ofNat (4*L) from (Int.ofNat_add_ofNat _ _).symm]
    have eq:Bp+Int.ofNat s+Int.ofNat (4*L)+1+Int.ofNat (6*m)-Bp=Int.ofNat (s+4*L+1+6*m):=by rw [castPay]; omega
    rw [eq] ; rfl
  rw [cast,atA] at p
  exact p

end TwoTapes.Physical.Preparation
