module
public import WindowTexActualRunWorkPrefixJoinMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Compact attained deterministic measured segment. The exact
physical seed and literal paid clock select its endpoint, not
a separate witness. The actual original Work and every prefix
are paired with physical visits, observer fields and proper return.
This factors the large selected alphabet out of composition. -/
structure TexActualObservedPaidSegmentMaterial {Q A B p:Nat}{Control Cmd Sym Reply U V:Type}
    (S:Table Q A B)
    (M:TrailingMachine p Control Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (wrap:Configuration Q A B → TrailingState p Control Sym Cmd)
    (Aobs:Fin A → U)(Bobs:Fin B → V)(returned:Fin Q)(ownsA ownsB:Int → Prop)
    (x:Configuration Q A B)(paid:Nat)(rows:List (TrailingReport p Cmd Reply)):Prop where
  work:texUnitOriginalRunWork M source coins paid (wrap x)=some (wrap (run S x paid),rows)
  prefixes:∀ t≤paid,∃ rs,texUnitOriginalRunWork M source coins t (wrap x)=some (wrap (run S x t),rs)
  visits:∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  proper:∀ t<paid,(run S x t).state≠returned
  aFields:∀ t≤paid,∀ z,Aobs ((run S x t).tapeA z)=Aobs (x.tapeA z)
  bFields:∀ t≤paid,∀ z,Bobs ((run S x t).tapeB z)=Bobs (x.tapeB z)

/-- Adjacent certified pieces compose by exact deterministic Work
join, actual half-open proper, and literal physical run addition.
The final report list is the actual concatenation, not re-elected. -/
theorem texActualObservedPaidSegmentAppendMaterial {Q A B p:Nat}{Control Cmd Sym Reply U V:Type}
    (S:Table Q A B)
    (M:TrailingMachine p Control Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (wrap:Configuration Q A B → TrailingState p Control Sym Cmd)
    (Aobs:Fin A → U)(Bobs:Fin B → V)(returned:Fin Q)(ownsA ownsB:Int → Prop)
    (x:Configuration Q A B)(m n:Nat)(before after:List (TrailingReport p Cmd Reply))
    (first:TexActualObservedPaidSegmentMaterial S M source coins wrap Aobs Bobs returned ownsA ownsB x m before)
    (next:TexActualObservedPaidSegmentMaterial S M source coins wrap Aobs Bobs returned ownsA ownsB (run S x m) n after):
    TexActualObservedPaidSegmentMaterial S M source coins wrap Aobs Bobs returned ownsA ownsB x (m+n) (before++after) := by
  constructor
  · rw [texActualMovingRunAddMaterial]
    exact texUnitOriginalRunWorkJoin M source coins m n (wrap x) (wrap (run S x m)) (wrap (run S (run S x m) n)) before after first.work next.work
  · intro t ht
    by_cases early:t≤m
    · exact first.prefixes t early
    · have date:m+(t-m)=t:=by omega
      obtain ⟨rs,report⟩:=next.prefixes (t-m) (by omega)
      refine ⟨before++rs,?_⟩
      rw [←date,texActualMovingRunAddMaterial]
      exact texUnitOriginalRunWorkJoin M source coins m (t-m) (wrap x) (wrap (run S x m)) (wrap (run S (run S x m) (t-m))) before rs first.work report
  · intro t ht
    by_cases early:t≤m
    · exact first.visits t early
    · have date:m+(t-m)=t:=by omega
      rw [←date,texActualMovingRunAddMaterial]
      exact next.visits _ (by omega)
  · intro t ht
    by_cases early:t<m
    · exact first.proper t early
    · have date:m+(t-m)=t:=by omega
      rw [←date,texActualMovingRunAddMaterial]
      exact next.proper _ (by omega)
  · intro t ht z
    by_cases early:t≤m
    · exact first.aFields t early z
    · have date:m+(t-m)=t:=by omega
      rw [←date,texActualMovingRunAddMaterial]
      exact (next.aFields _ (by omega) z).trans (first.aFields m le_rfl z)
  · intro t ht z
    by_cases early:t≤m
    · exact first.bFields t early z
    · have date:m+(t-m)=t:=by omega
      rw [←date,texActualMovingRunAddMaterial]
      exact (next.bFields _ (by omega) z).trans (first.bFields m le_rfl z)

end TwoTapes.Physical.Preparation
