module
public import WindowTexOriginalSecondDispatcherWordRefinementPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texSecondDispatcherMaterialEcho {n : Nat} (u : Int → Fin n) (z : Int) : overwrite u z (u z)=u := by
  funext i
  by_cases eq : i=z
  · simp [overwrite,eq]
  · simp [overwrite,eq]

/-- This is the literal selected stamp controller, replaying the actual
positive bank from the first reached corrected mode. The generalized
physical carrier is preserved; no equality to an old packed carrier. -/
theorem texOriginalSecondDispatcherWordRefinementPositiveRunMaterial {a b : Nat} (stamp : Fin b→Fin b)
    (old : Table 116 a b)
    (second : Table 21 a b)
    (c : Configuration 116 a b) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=114) :
    let T := texOriginalSecondDispatcherWordRefinement stamp old second
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    let seed : Configuration 21 a b :=
      ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    ∀ j : Nat, R (first+1+j)=literalSecondNewCfg (run second seed j) := by
  intro T R x seed j
  have firstPose : R first=literalSecondOldCfg x :=
    texOriginalSecondDispatcherWordRefinementPrefix stamp old second c first earlier first (Nat.le_refl _)
  have entered : R (first+1)=literalSecondNewCfg seed := by
    change step T (R first)=_
    rw [firstPose]
    have h : literalSecondOldMode x.state=114 := Fin.ext (congrArg (fun u : Fin 116 => u.val) ready)
    have row : T (literalSecondOldMode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨literalSecondNewMode 0,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      unfold T texOriginalSecondDispatcherWordRefinement
      rw [ite_eq_left h]
    unfold step literalSecondOldCfg literalSecondNewCfg
    dsimp only
    rw [row,texSecondDispatcherMaterialEcho,texSecondDispatcherMaterialEcho]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have one (z : Configuration 21 a b) :
      step T (literalSecondNewCfg z)=literalSecondNewCfg (step second z) := by
    let u := literalSecondNewMode z.state
    have p : u≠114 := by
      intro eq
      have h := congrArg (fun u : Fin 138 => u.val) eq
      change 117+z.state.val=114 at h
      omega
    have q : u≠115 := by
      intro eq
      have h := congrArg (fun u : Fin 138 => u.val) eq
      change 117+z.state.val=115 at h
      omega
    have r : u≠116 := by
      intro eq
      have h := congrArg (fun u : Fin 138 => u.val) eq
      change 117+z.state.val=116 at h
      omega
    have out : ¬u.val<116 := by change ¬(117+z.state.val<116); omega
    have sub : u.val-117=z.state.val := by change 117+z.state.val-117=z.state.val; omega
    have box : Fin.ofNat 21 z.state.val=z.state := Fin.ext (Nat.mod_eq_of_lt z.state.isLt)
    have row : T u (z.tapeA z.headA) (z.tapeB z.headB)=
        let r₀ := second z.state (z.tapeA z.headA) (z.tapeB z.headB)
        ⟨literalSecondNewMode r₀.state,r₀.writeA,r₀.writeB,r₀.moveA,r₀.moveB⟩ := by
      unfold T texOriginalSecondDispatcherWordRefinement
      rw [ite_eq_right p,ite_eq_right q,dite_eq_right out,ite_eq_right r,sub,box]
    unfold step literalSecondNewCfg
    dsimp only
    exact congrArg (fun act => (⟨act.state,overwrite z.tapeA z.headA act.writeA,overwrite z.tapeB z.headB act.writeB,
      z.headA+act.moveA.delta,z.headB+act.moveB.delta⟩ :
      Configuration 138 a b)) row
  induction j with
  | zero => exact entered
  | succ j ih =>
    change step T (R (first+1+j))=literalSecondNewCfg (step second (run second seed j))
    rw [ih]
    exact one _

theorem texOriginalSecondDispatcherWordRefinementZeroRunMaterial {a b : Nat} (stamp : Fin b→Fin b)
    (old : Table 116 a b)
    (second : Table 21 a b)
    (c : Configuration 116 a b) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=115) :
    let T := texOriginalSecondDispatcherWordRefinement stamp old second
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    R (first+1)=⟨116,x.tapeA,overwrite x.tapeB x.headB (stamp (x.tapeB x.headB)),x.headA,x.headB⟩ := by
  intro T R x
  have firstPose : R first=literalSecondOldCfg x :=
    texOriginalSecondDispatcherWordRefinementPrefix stamp old second c first earlier first (Nat.le_refl _)
  have h : literalSecondOldMode x.state=115 := Fin.ext (congrArg (fun u : Fin 116 => u.val) ready)
  have p : literalSecondOldMode x.state≠114 := by rw [h]; decide
  have row : T (literalSecondOldMode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨116,x.tapeA x.headA,stamp (x.tapeB x.headB),.stay,.stay⟩ := by
    unfold T texOriginalSecondDispatcherWordRefinement
    rw [ite_eq_right p,ite_eq_left h]
  change step T (R first)=_
  rw [firstPose]
  unfold step literalSecondOldCfg
  dsimp only
  rw [row,texSecondDispatcherMaterialEcho]
  simp only [Motion.delta,Int.add_zero]

end TwoTapes.Physical.Preparation
