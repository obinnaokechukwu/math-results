module
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual visited physical configurations of the same reached
table preserve any common spatial predicate and avoid both controller
dispatchers before the measured summed cut. The seam belongs to the
right interval for a strict prefix. -/
theorem texActualLatePhysicalPostProperPrefixJoinMaterial {Q a b:Nat}
    (S:Table Q a b) (seed:Configuration Q a b) (m n r:Nat)
    (space:Configuration Q a b → Prop) (zero returned:Fin Q) :
    let middle:=run S seed m
    let branch:=run S middle n
    let avoid:=fun c:Configuration Q a b => c.state≠zero ∧ c.state≠returned
    (∀ t≤m,space (run S seed t)) →
    (∀ t≤n,space (run S middle t)) →
    (∀ t≤r,space (run S branch t)) →
    (∀ t<m,avoid (run S seed t)) →
    (∀ t<n,avoid (run S middle t)) →
    (∀ t<r,avoid (run S branch t)) →
    (∀ t≤m+n+r,space (run S seed t)) ∧
    (∀ t<m+n+r,(run S seed t).state≠zero) ∧
    (∀ t<m+n+r,(run S seed t).state≠returned) := by
  intro middle branch avoid first second third firstAvoid secondAvoid thirdAvoid
  have seam : run S seed (m+n)=branch := texActualMovingRunAddMaterial S seed m n
  have position (t:Nat)(ht:t≤m+n+r):space (run S seed t) := by
    by_cases h:t≤m
    · exact first t h
    · by_cases h2:t≤m+n
      · let d:=t-m
        have date:m+d=t := by dsimp [d]; omega
        have cap:d≤n := by dsimp [d]; omega
        rw [←date,texActualMovingRunAddMaterial]
        exact second d cap
      · let d:=t-(m+n)
        have date:m+n+d=t := by dsimp [d]; omega
        have cap:d≤r := by dsimp [d]; omega
        rw [←date,texActualMovingRunAddMaterial,seam]
        exact third d cap
  have proper (t:Nat)(ht:t<m+n+r):avoid (run S seed t) := by
    by_cases h:t<m
    · exact firstAvoid t h
    · by_cases h2:t<m+n
      · let d:=t-m
        have date:m+d=t := by dsimp [d]; omega
        have cap:d<n := by dsimp [d]; omega
        rw [←date,texActualMovingRunAddMaterial]
        exact secondAvoid d cap
      · let d:=t-(m+n)
        have date:m+n+d=t := by dsimp [d]; omega
        have cap:d<r := by dsimp [d]; omega
        rw [←date,texActualMovingRunAddMaterial,seam]
        exact thirdAvoid d cap
  exact ⟨position,fun t ht=>(proper t ht).1,fun t ht=>(proper t ht).2⟩

end TwoTapes.Physical.Preparation
