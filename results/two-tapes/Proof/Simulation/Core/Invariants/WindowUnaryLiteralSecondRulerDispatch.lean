module
public import WindowUnaryConsumedPackedCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def literalSecondOldMode (q : Fin 116) : Fin 138 := ⟨q.val,by have h := q.isLt; omega⟩
def literalSecondNewMode (q : Fin 21) : Fin 138 := ⟨117+q.val,by have h := q.isLt; omega⟩

def literalSecondOldCfg {a b : Nat} (c : Configuration 116 a b) : Configuration 138 a b :=
  ⟨literalSecondOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩
def literalSecondNewCfg {a b : Nat} (c : Configuration 21 a b) : Configuration 138 a b :=
  ⟨literalSecondNewMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- The positive branch enters the paid second ruler bank. The zero
branch really stamps the one owned B cell. Both use the original
corrected dispatch numbers but do not identify unproved old tables. -/
def literalSecondRulerDispatch {a b : Nat} (hb : 0<b)
    (old : Table 116 (ConsumedPackedA a) (ConsumedPackedB b))
    (second : Table 21 (ConsumedPackedA a) (ConsumedPackedB b)) :
    Table 138 (ConsumedPackedA a) (ConsumedPackedB b) :=
  fun q u v =>
    if q=114 then ⟨literalSecondNewMode 0,u,v,.stay,.stay⟩
    else if q=115 then ⟨116,u,consumedPackedSeedB hb v,.stay,.stay⟩
    else if h : q.val<116 then
      let r := old ⟨q.val,h⟩ u v
      ⟨literalSecondOldMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else if q=116 then ⟨q,u,v,.stay,.stay⟩
    else
      let r := second (Fin.ofNat 21 (q.val-117)) u v
      ⟨literalSecondNewMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩

private theorem secondHold {n : Nat} (u : Int → Fin n) (z : Int) : overwrite u z (u z)=u := by
  funext i
  by_cases eq : i=z <;> simp [overwrite,eq]

/-- Prefix is the same old physical run, not only its final head
positions. Selected branch can be used only after its first real cut. -/
theorem literalSecondDispatchPrefix {a b : Nat} (hb : 0<b)
    (old : Table 116 (ConsumedPackedA a) (ConsumedPackedB b))
    (second : Table 21 (ConsumedPackedA a) (ConsumedPackedB b))
    (c : Configuration 116 (ConsumedPackedA a) (ConsumedPackedB b)) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115) :
    ∀ t≤first,
      run (literalSecondRulerDispatch hb old second) (literalSecondOldCfg c) t=
        literalSecondOldCfg (run old c t) := by
  let T := literalSecondRulerDispatch hb old second
  have one (z : Configuration 116 (ConsumedPackedA a) (ConsumedPackedB b))
      (p : z.state≠114) (q : z.state≠115) :
      step T (literalSecondOldCfg z)=literalSecondOldCfg (step old z) := by
    have p' : literalSecondOldMode z.state≠114 := by
      intro h
      exact p (Fin.ext (congrArg (fun u : Fin 138 => u.val) h))
    have q' : literalSecondOldMode z.state≠115 := by
      intro h
      exact q (Fin.ext (congrArg (fun u : Fin 138 => u.val) h))
    have bound : (literalSecondOldMode z.state).val<116 := z.state.isLt
    have box : (⟨(literalSecondOldMode z.state).val,bound⟩ : Fin 116)=z.state := rfl
    have row : T (literalSecondOldMode z.state) (z.tapeA z.headA) (z.tapeB z.headB)=
        let r := old z.state (z.tapeA z.headA) (z.tapeB z.headB)
        ⟨literalSecondOldMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      unfold T literalSecondRulerDispatch
      rw [ite_eq_right p',ite_eq_right q',dite_eq_left bound,box]
    unfold step literalSecondOldCfg
    dsimp only
    rw [row]
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (literalSecondOldCfg c) t)=literalSecondOldCfg (step old (run old c t))
    rw [ih (by omega)]
    exact one _ (earlier t (by omega)).1 (earlier t (by omega)).2

theorem literalSecondDispatchPositive {a b : Nat} (hb : 0<b)
    (old : Table 116 (ConsumedPackedA a) (ConsumedPackedB b))
    (second : Table 21 (ConsumedPackedA a) (ConsumedPackedB b))
    (c : Configuration 116 (ConsumedPackedA a) (ConsumedPackedB b)) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=114) :
    let T := literalSecondRulerDispatch hb old second
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    let seed : Configuration 21 (ConsumedPackedA a) (ConsumedPackedB b) :=
      ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    ∀ j : Nat, R (first+1+j)=literalSecondNewCfg (run second seed j) := by
  intro T R x seed j
  have firstPose : R first=literalSecondOldCfg x :=
    literalSecondDispatchPrefix hb old second c first earlier first (Nat.le_refl _)
  have entered : R (first+1)=literalSecondNewCfg seed := by
    change step T (R first)=_
    rw [firstPose]
    have h : literalSecondOldMode x.state=114 := Fin.ext (congrArg (fun u : Fin 116 => u.val) ready)
    have row : T (literalSecondOldMode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨literalSecondNewMode 0,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      unfold T literalSecondRulerDispatch
      rw [ite_eq_left h]
    unfold step literalSecondOldCfg literalSecondNewCfg
    dsimp only
    rw [row,secondHold,secondHold]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have one (z : Configuration 21 (ConsumedPackedA a) (ConsumedPackedB b)) :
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
      unfold T literalSecondRulerDispatch
      rw [ite_eq_right p,ite_eq_right q,dite_eq_right out,ite_eq_right r,sub,box]
    unfold step literalSecondNewCfg
    dsimp only
    exact congrArg (fun act => (⟨act.state,overwrite z.tapeA z.headA act.writeA,overwrite z.tapeB z.headB act.writeB,
      z.headA+act.moveA.delta,z.headB+act.moveB.delta⟩ :
      Configuration 138 (ConsumedPackedA a) (ConsumedPackedB b))) row
  induction j with
  | zero => exact entered
  | succ j ih =>
    change step T (R (first+1+j))=literalSecondNewCfg (step second (run second seed j))
    rw [ih]
    exact one _

theorem literalSecondDispatchZero {a b : Nat} (hb : 0<b)
    (old : Table 116 (ConsumedPackedA a) (ConsumedPackedB b))
    (second : Table 21 (ConsumedPackedA a) (ConsumedPackedB b))
    (c : Configuration 116 (ConsumedPackedA a) (ConsumedPackedB b)) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠114 ∧ (run old c t).state≠115)
    (ready : (run old c first).state=115) :
    let T := literalSecondRulerDispatch hb old second
    let R := run T (literalSecondOldCfg c)
    let x := run old c first
    R (first+1)=⟨116,x.tapeA,overwrite x.tapeB x.headB (consumedPackedSeedB hb (x.tapeB x.headB)),x.headA,x.headB⟩ := by
  intro T R x
  have firstPose : R first=literalSecondOldCfg x :=
    literalSecondDispatchPrefix hb old second c first earlier first (Nat.le_refl _)
  have h : literalSecondOldMode x.state=115 := Fin.ext (congrArg (fun u : Fin 116 => u.val) ready)
  have p : literalSecondOldMode x.state≠114 := by rw [h]; decide
  have row : T (literalSecondOldMode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨116,x.tapeA x.headA,consumedPackedSeedB hb (x.tapeB x.headB),.stay,.stay⟩ := by
    unfold T literalSecondRulerDispatch
    rw [ite_eq_right p,ite_eq_left h]
  change step T (R first)=_
  rw [firstPose]
  unfold step literalSecondOldCfg
  dsimp only
  rw [row,secondHold]
  simp only [Motion.delta,Int.add_zero]

end TwoTapes.Physical.Preparation
