module
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal all-prefix physical observation on an actual successful
moving segment. Restrict B to the original header coordinates, not
the mutable W payload. A full successful segment is never a parent
return, even at its attained final mode. -/
structure TexActualMovingObservedQuietPrefixMaterial {q A B:Nat}{U V:Type}
    (S:Table q A B)(ownsA ownsB:Int→Prop)(Aobs:Fin A→U)(Bobs:Fin B→V)
    (returned:Fin q)(Bp:Int)(s:Nat)(x:Configuration q A B)(paid:Nat):Prop where
  visits:∀t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  aFields:∀t≤paid,∀z,Aobs ((run S x t).tapeA z)=Aobs (x.tapeA z)
  bFields:∀t≤paid,∀i<s,Bobs ((run S x t).tapeB (Bp+Int.ofNat i))=Bobs (x.tapeB (Bp+Int.ofNat i))
  proper:∀t≤paid,(run S x t).state≠returned

theorem texActualMovingObservedQuietPrefixJoinMaterial {q A B:Nat}{U V:Type}
    (S:Table q A B)(ownsA ownsB:Int→Prop)(Aobs:Fin A→U)(Bobs:Fin B→V)
    (returned:Fin q)(Bp:Int)(s:Nat)(x:Configuration q A B)(m n:Nat)
    (one:TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs returned Bp s x m)
    (two:TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs returned Bp s (run S x m) n):
    TexActualMovingObservedQuietPrefixMaterial S ownsA ownsB Aobs Bobs returned Bp s x (m+n):=by
  constructor
  · intro t ht
    by_cases early:t≤m
    · exact one.visits t early
    · have h:m+(t-m)=t:=by omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact two.visits _ (by omega)
  · intro t ht z
    by_cases early:t≤m
    · exact one.aFields t early z
    · have h:m+(t-m)=t:=by omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact (two.aFields _ (by omega) z).trans (one.aFields m le_rfl z)
  · intro t ht i hi
    by_cases early:t≤m
    · exact one.bFields t early i hi
    · have h:m+(t-m)=t:=by omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact (two.bFields _ (by omega) i hi).trans (one.bFields m le_rfl i hi)
  · intro t ht
    by_cases early:t≤m
    · exact one.proper t early
    · have h:m+(t-m)=t:=by omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact two.proper _ (by omega)

end TwoTapes.Physical.Preparation
