module
public import WindowTexActualR6LateRangeTwoLayoutMaterial
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The very same literal measured positive local branch, its exact paid
clock and exact local endpoint. This named expression only abbreviates
the existing physical run; it adds no state, tape field, or tick. -/
def texActualLatePositiveCompactOutcomeMaterial {W:TexActualR6CoreWidthsMaterial} {a b:Nat}
    (C:TexActualR6LateRangeTwoBanksMaterial W a b) (c:Configuration 2 a b)
    (Bp Bc:Int) (m s u e:Nat) (center:Fin W.lanes→Nat) : Nat × Configuration 32 a b :=
  let stageSeed:=phaseSpliceOldCfg (11*W.lanes+1) (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
  let R:=run C.stages stageSeed
  let cut:=(u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
  let n:=4*m+1
  let bill:=fun j : Fin W.lanes=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
  let total:=(List.ofFn bill).sum
  let out:=R (cut+total)
  let seed:=phaseSpliceView (0:Fin 2) out
  let branchSeed:=phaseSpliceView (0:Fin 32) out
  let pTime:=(s+1)+(e+(e+e))+s
  let aTime:=((Bc-1)-seed.headB).toNat+1+1
  let branchPaid:=pTime+aTime+(e+(e+e)+e)+(n+(n+n+(e+e)))
  (cut+total+1+branchPaid,run C.positive branchSeed branchPaid)

end TwoTapes.Physical.Preparation
