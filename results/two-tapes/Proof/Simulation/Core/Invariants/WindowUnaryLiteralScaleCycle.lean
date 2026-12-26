module
public import WindowUnaryHalfCore
public import WindowUnaryLiteralMeasuredShortTrim

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Five unchanged copies of the genuine nine-state original half pass, one
independently verified literal measured trim, then done/refuse. Neither s nor u is stored in
the finite control. The trim bank starts only on the fifth success
returned at the *real* low anchor by the old half bank. -/
def literalScaleHalfMode (p : Fin 5) (q : Fin 9) : Fin 52 :=
  ⟨9*p.val+q.val,by have hp := p.isLt; have hq := q.isLt; omega⟩

def literalScaleTrimMode (q : Fin 5) : Fin 52 :=
  ⟨45+q.val,by have h := q.isLt; omega⟩

def literalScaleAfterHalf (p : Fin 5) (q : Fin 9) : Fin 52 :=
  if q=6 then 50
  else if q=7 then
    if p=4 then literalScaleTrimMode 0
    else literalScaleHalfMode (Fin.ofNat 5 (p.val+1)) 0
  else if q=8 then 51
  else literalScaleHalfMode p q

def literalScaleAfterTrim (q : Fin 5) : Fin 52 :=
  if q=3 then literalScaleHalfMode 0 0
  else if q=4 then 51
  else literalScaleTrimMode q

def literalScaleCycleTable {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) : Table 52 a b :=
  fun q x y =>
    if q.val<45 then
      let stage := Fin.ofNat 5 (q.val/9)
      let localMode := Fin.ofNat 9 (q.val%9)
      let row := unaryHalfTable U localMode x y
      ⟨literalScaleAfterHalf stage row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else if q.val<50 then
      let localMode := Fin.ofNat 5 (q.val-45)
      let row := literalMeasuredShortTrimTable S localMode x y
      ⟨literalScaleAfterTrim row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Raw full tape/head embeddings; only finite mode codes change. -/
def literalScaleHalfLift {a b : Nat} (p : Fin 5) (c : Configuration 9 a b) : Configuration 52 a b :=
  ⟨literalScaleAfterHalf p c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def literalScaleTrimLift {a b : Nat} (c : Configuration 5 a b) : Configuration 52 a b :=
  ⟨literalScaleAfterTrim c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem literalScaleCycleHalfRow {a b pa pb z : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := z) U) (p : Fin 5) (q : Fin 9) (x : Fin a) (y : Fin b)
    (active : q.val<6) :
    let old := unaryHalfTable U q x y
    literalScaleCycleTable S (literalScaleAfterHalf p q) x y =
      ⟨literalScaleAfterHalf p old.state,old.writeA,old.writeB,old.moveA,old.moveB⟩ := by
  have h6 : q≠(6 : Fin 9) := by
    intro bad
    have eq := congrArg (fun v : Fin 9 => v.val) bad
    change q.val=6 at eq
    omega
  have h7 : q≠(7 : Fin 9) := by
    intro bad
    have eq := congrArg (fun v : Fin 9 => v.val) bad
    change q.val=7 at eq
    omega
  have h8 : q≠(8 : Fin 9) := by
    intro bad
    have eq := congrArg (fun v : Fin 9 => v.val) bad
    change q.val=8 at eq
    omega
  have code : literalScaleAfterHalf p q=literalScaleHalfMode p q := by
    simp only [literalScaleAfterHalf,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8]
  have pBound := p.isLt
  have qBound := q.isLt
  have inside : (literalScaleHalfMode p q).val<45 := by
    change 9*p.val+q.val<45
    omega
  have first : (literalScaleHalfMode p q).val/9=p.val := by
    change (9*p.val+q.val)/9=p.val
    omega
  have second : (literalScaleHalfMode p q).val%9=q.val := by
    change (9*p.val+q.val)%9=q.val
    omega
  have rawP : Fin.ofNat 5 p.val=p := Fin.ext (Nat.mod_eq_of_lt pBound)
  have rawQ : Fin.ofNat 9 q.val=q := Fin.ext (Nat.mod_eq_of_lt qBound)
  rw [code]
  unfold literalScaleCycleTable
  dsimp only
  rw [ite_eq_left inside,first,second,rawP,rawQ]

theorem literalScaleCycleTrimRow {a b pa pb z : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := z) U) (q : Fin 5) (x : Fin a) (y : Fin b)
    (active : q.val<3) :
    let old := literalMeasuredShortTrimTable S q x y
    literalScaleCycleTable S (literalScaleAfterTrim q) x y =
      ⟨literalScaleAfterTrim old.state,old.writeA,old.writeB,old.moveA,old.moveB⟩ := by
  have h3 : q≠(3 : Fin 5) := by
    intro bad
    have eq := congrArg (fun v : Fin 5 => v.val) bad
    change q.val=3 at eq
    omega
  have h4 : q≠(4 : Fin 5) := by
    intro bad
    have eq := congrArg (fun v : Fin 5 => v.val) bad
    change q.val=4 at eq
    omega
  have code : literalScaleAfterTrim q=literalScaleTrimMode q := by
    simp only [literalScaleAfterTrim,ite_eq_right h3,ite_eq_right h4]
  have qBound := q.isLt
  have notHalf : ¬((literalScaleTrimMode q).val<45) := by
    change ¬(45+q.val<45)
    omega
  have inside : (literalScaleTrimMode q).val<50 := by
    change 45+q.val<50
    omega
  have raw : (literalScaleTrimMode q).val-45=q.val := by
    change 45+q.val-45=q.val
    omega
  have rawQ : Fin.ofNat 5 q.val=q := Fin.ext (Nat.mod_eq_of_lt qBound)
  rw [code]
  unfold literalScaleCycleTable
  dsimp only
  rw [ite_eq_right notHalf,ite_eq_left inside,raw,rawQ]

/-- Install the exact local half rows in a physical cycle bank.
The actual producing row sends local done/fail to the proper new
outer mode; it is included at the endpoint without a switch tick. -/
theorem literalScaleHalfCycleReplay {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (bank : Fin 5)
    (c : Configuration 9 a b) (limit : Nat)
    (active : ∀ t : Nat, t<limit → (run (unaryHalfTable U) c t).state.val<6) :
    ∀ t : Nat, t≤limit →
      run (literalScaleCycleTable S) (literalScaleHalfLift bank c) t=
        literalScaleHalfLift bank (run (unaryHalfTable U) c t) := by
  have stepEq (x : Configuration 9 a b) (ready : x.state.val<6) :
      step (literalScaleCycleTable S) (literalScaleHalfLift bank x)=
        literalScaleHalfLift bank (step (unaryHalfTable U) x) := by
    unfold step literalScaleHalfLift
    dsimp only
    rw [literalScaleCycleHalfRow S bank x.state (x.tapeA x.headA) (x.tapeB x.headB) ready]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (literalScaleCycleTable S) (run (literalScaleCycleTable S) (literalScaleHalfLift bank c) j)=
      literalScaleHalfLift bank (step (unaryHalfTable U) (run (unaryHalfTable U) c j))
    rw [ih (by omega)]
    exact stepEq _ (active j (by omega))

/-- Install exact physical trim rows up through their producing
edge. Local q3 contributes the already measured last tick and
lands in the next half bank, with no extra dispatch or head move. -/
theorem literalScaleTrimCycleReplay {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (c : Configuration 5 a b) (limit : Nat)
    (active : ∀ t : Nat, t<limit → (run (literalMeasuredShortTrimTable S) c t).state.val<3) :
    ∀ t : Nat, t≤limit →
      run (literalScaleCycleTable S) (literalScaleTrimLift c) t=
        literalScaleTrimLift (run (literalMeasuredShortTrimTable S) c t) := by
  have one (x : Configuration 5 a b) (ready : x.state.val<3) :
      step (literalScaleCycleTable S) (literalScaleTrimLift x)=
        literalScaleTrimLift (step (literalMeasuredShortTrimTable S) x) := by
    unfold step literalScaleTrimLift
    dsimp only
    rw [literalScaleCycleTrimRow S x.state (x.tapeA x.headA) (x.tapeB x.headB) ready]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (literalScaleCycleTable S) (run (literalScaleCycleTable S) (literalScaleTrimLift c) j)=
      literalScaleTrimLift (step (literalMeasuredShortTrimTable S) (run (literalMeasuredShortTrimTable S) c j))
    rw [ih (by omega)]
    exact one _ (active j (by omega))

end TwoTapes.Physical.Preparation
