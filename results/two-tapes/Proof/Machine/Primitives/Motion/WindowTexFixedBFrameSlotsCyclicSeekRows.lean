module
public import WindowTexFixedBFrameSlotsMeasuredCounterSegment
public import WindowTexFixedBFrameSlotsMeasuredNavSegment

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texFrameSlotsHighMode (K : Nat) (v : Fin 4) : Fin (texFrameSlotsModeCount K) :=
  ⟨12+v.val,by have h := v.isLt; unfold texFrameSlotsModeCount; omega⟩

def texFrameSlotsShortHighMode (K : Nat) : Fin (texFrameSlotsModeCount K) :=
  ⟨texFrameSlotsAux K,by unfold texFrameSlotsAux texFrameSlotsModeCount; omega⟩

def texFrameSlotsCountLowMode (K : Nat) : Fin (texFrameSlotsModeCount K) :=
  ⟨texFrameSlotsAux K+1,by unfold texFrameSlotsAux texFrameSlotsModeCount; omega⟩

def texFrameSlotsVariant (g : Fin 2) (overflow : Bool) : Fin 4 :=
  ⟨2*g.val+(if overflow then 1 else 0),by have h := g.isLt; cases overflow <;> simp <;> omega⟩

theorem texFrameSlotsCounterTerminalRoute {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (g : Fin 2) (overflow : Bool) (x : Fin a) (y : Fin b) :
    let q := texFrameSlotsCounterMode K g (if overflow then 5 else 4)
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh q x y=
      ⟨texFrameSlotsHighMode K (texFrameSlotsVariant g overflow),x,y,.stay,.stay⟩ := by
  intro q
  have gv := g.isLt
  have qBound : q.val<12 := by
    change 6*g.val+(if overflow then (5 : Fin 6) else 4).val<12
    cases overflow <;> simp <;> omega
  have generation : q.val/6=g.val := by
    change (6*g.val+(if overflow then (5 : Fin 6) else 4).val)/6=g.val
    cases overflow <;> simp <;> omega
  have digit : q.val%6=(if overflow then 5 else 4) := by
    change (6*g.val+(if overflow then (5 : Fin 6) else 4).val)%6=_
    cases overflow <;> simp <;> omega
  have noWork : ¬q.val%6<4 := by rw [digit]; cases overflow <;> decide
  unfold texFrameSlotsCyclicTable
  rw [ite_eq_left qBound]
  dsimp only
  rw [ite_eq_right noWork,generation]
  have flag : (if q.val%6=5 then 1 else 0)=(if overflow then 1 else 0) := by
    rw [digit]
    cases overflow <;> decide
  have cap := (texFrameSlotsHighMode K (texFrameSlotsVariant g overflow)).isLt
  change 12+(2*g.val+(if overflow then 1 else 0))<texFrameSlotsModeCount K at cap
  have code : 12+2*g.val+(if q.val%6=5 then 1 else 0)=
      12+(2*g.val+(if overflow then 1 else 0)) := by rw [flag,Nat.add_assoc]
  have rawCap : 12+2*g.val+(if q.val%6=5 then 1 else 0)<texFrameSlotsModeCount K := code.symm ▸ cap
  exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
    (⟨mode,x,y,.stay,.stay⟩ : Instruction (texFrameSlotsModeCount K) a b))
    (Fin.ext ((Nat.mod_eq_of_lt rawCap).trans code))

theorem texFrameSlotsSeekArithmeticHighRow {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (v : Fin 4) (x : Fin a) (y : Fin b) :
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh (texFrameSlotsHighMode K v) x y=
      ⟨if F.hi y then texFrameSlotsNavMode K v 0 else texFrameSlotsHighMode K v,
        x,y,.stay,if F.hi y then .stay else .right⟩ := by
  have hv := v.isLt
  have noCounter : ¬(texFrameSlotsHighMode K v).val<12 := by
    change ¬12+v.val<12
    omega
  have seek : (texFrameSlotsHighMode K v).val<16 := by
    change 12+v.val<16
    omega
  unfold texFrameSlotsCyclicTable
  rw [ite_eq_right noCounter,ite_eq_left seek]
  by_cases atEnd : F.hi y=true
  · rw [ite_eq_left atEnd,ite_eq_left atEnd,ite_eq_left atEnd]
    have index : (texFrameSlotsHighMode K v).val-12=v.val := by
      change 12+v.val-12=v.val
      omega
    rw [index]
    have cap := (texFrameSlotsNavMode K v (0 : Fin (K+1))).isLt
    change 16+v.val*(K+1)<texFrameSlotsModeCount K at cap
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.stay⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt cap))
  · rw [ite_eq_right atEnd,ite_eq_right atEnd,ite_eq_right atEnd]
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.right⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt (texFrameSlotsHighMode K v).isLt))

theorem texFrameSlotsSeekShortHighRow {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (x : Fin a) (y : Fin b) :
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh (texFrameSlotsShortHighMode K) x y=
      ⟨if shortHigh y then texFrameSlotsCountLowMode K else texFrameSlotsShortHighMode K,
        x,y,.stay,if shortHigh y then .stay else .right⟩ := by
  have h12 : ¬(texFrameSlotsShortHighMode K).val<12 := by
    change ¬texFrameSlotsAux K<12
    unfold texFrameSlotsAux
    omega
  have h16 : ¬(texFrameSlotsShortHighMode K).val<16 := by
    change ¬texFrameSlotsAux K<16
    unfold texFrameSlotsAux
    omega
  have noNav : ¬(texFrameSlotsShortHighMode K).val<texFrameSlotsAux K := Nat.lt_irrefl _
  have high : (texFrameSlotsShortHighMode K).val=texFrameSlotsAux K := rfl
  unfold texFrameSlotsCyclicTable
  dsimp only
  rw [ite_eq_right h12,ite_eq_right h16,ite_eq_right noNav,ite_eq_left high]
  by_cases stopped : shortHigh y=true
  · rw [ite_eq_left stopped,ite_eq_left stopped,ite_eq_left stopped]
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.stay⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt (texFrameSlotsCountLowMode K).isLt))
  · rw [ite_eq_right stopped,ite_eq_right stopped,ite_eq_right stopped]
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.right⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt (texFrameSlotsShortHighMode K).isLt))

theorem texFrameSlotsSeekArithmeticLowRow {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (x : Fin a) (y : Fin b) :
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh (texFrameSlotsCountLowMode K) x y=
      ⟨if F.lo y then texFrameSlotsCounterMode K 1 0 else texFrameSlotsCountLowMode K,
        x,y,.stay,if F.lo y then .stay else .left⟩ := by
  have val : (texFrameSlotsCountLowMode K).val=texFrameSlotsAux K+1 := rfl
  have h12 : ¬(texFrameSlotsCountLowMode K).val<12 := by rw [val]; unfold texFrameSlotsAux; omega
  have h16 : ¬(texFrameSlotsCountLowMode K).val<16 := by rw [val]; unfold texFrameSlotsAux; omega
  have noNav : ¬(texFrameSlotsCountLowMode K).val<texFrameSlotsAux K := by omega
  have noHigh : (texFrameSlotsCountLowMode K).val≠texFrameSlotsAux K := by omega
  unfold texFrameSlotsCyclicTable
  dsimp only
  rw [ite_eq_right h12,ite_eq_right h16,ite_eq_right noNav,ite_eq_right noHigh,ite_eq_left val]
  by_cases stopped : F.lo y=true
  · rw [ite_eq_left stopped,ite_eq_left stopped,ite_eq_left stopped]
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.stay⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt (texFrameSlotsCounterMode K 1 0).isLt))
  · rw [ite_eq_right stopped,ite_eq_right stopped,ite_eq_right stopped]
    exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
      (⟨mode,x,y,.stay,.left⟩ : Instruction (texFrameSlotsModeCount K) a b))
      (Fin.ext (Nat.mod_eq_of_lt (texFrameSlotsCountLowMode K).isLt))

end TwoTapes.Physical.Preparation
