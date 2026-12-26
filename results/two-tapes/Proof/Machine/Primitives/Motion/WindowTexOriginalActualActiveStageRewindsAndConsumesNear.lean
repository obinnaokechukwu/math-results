module
public import WindowTexOriginalActualActiveStageMarkNear
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexActualSuccessShiftPrimitiveRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualStageDatumFromOldA {p a k g : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (x y : Fin (TexActualSuccessShiftA p a))
    (held : stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y) :
    texEpochIncomingSlotDatum hp E x lane=texEpochIncomingSlotDatum hp E y lane := by
  unfold texEpochIncomingSlotDatum texOriginalDirectActualAFieldOrder
  change E (stationaryTaggedSlotData hp (stationarySlotOld (by decide : 0<2)
    (stationarySlotWord (stationarySlotPayload (by decide : 0<2) x)
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) x))))) lane=
    E (stationaryTaggedSlotData hp (stationarySlotOld (by decide : 0<2)
    (stationarySlotWord (stationarySlotPayload (by decide : 0<2) y)
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) y))))) lane
  rw [stationarySlotOld_word,stationarySlotOld_word,held]

def texOriginalActualStageLeaveFar {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.left,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

def texOriginalActualStageNearErase {p a b : Nat} : Table 2 (TexActualSuccessShiftA p a) b :=
  fun q x y=>if q=0 then ⟨1,texEpochSlotOneWindowCapPut x false,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

/-- After retain+append, the stage is physically filled through
its true far cap. Skip that cap, seek the unique near cap, erase
it in one actual row. Now the full staged record can be read from
near to far with precisely one stop marker. No stage datum or
old raw A changes, and B is parked at its actual current head. -/
theorem texOriginalActualActiveStageRewindsAndConsumesNear {p a b : Nat}
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (base : Int) (m : Nat) (mp : 0<m) (atFar : c.headA=base+Int.ofNat (6*m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (base+Int.ofNat i))=decide (i=0∨i=6*m))
    (ownsA ownsB writesA : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i≤6*m,ownsA (base+Int.ofNat i)) (grant : writesA base) :
    let cross := texOriginalActualStageLeaveFar (a:=TexActualSuccessShiftA p a) (b:=b)
    let seek := signedRulerDriveTable (b:=b) (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left .stay false
    let pair := phaseSpliceTable cross seek (1:Fin 2) (0:Fin 2)
    let erase := texOriginalActualStageNearErase (p:=p) (a:=a) (b:=b)
    let T := phaseSpliceTable pair erase (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let paid := 1+6*m+1
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 4 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 4 (1:Fin 2) ∧ y.headA=base ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (base+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠base→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ writesA base := by
  intro cross seek pair erase T R paid y
  have spanPos : 0<6*m := by omega
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have crossEnd : run cross c 1=⟨1,c.tapeA,c.tapeB,base+Int.ofNat (6*m-1),c.headB⟩ := by
    change step cross c=_
    unfold step
    dsimp only [cross,texOriginalActualStageLeaveFar]
    rw [entry,ite_eq_left rfl,echo,echo,atFar]
    simp only [Motion.delta,Int.add_zero]
    congr 1
    change base+((6*m:Nat):Int)-1=base+((6*m-1:Nat):Int)
    omega
  have crossRun : ReadOnlyBankRun cross c 1 1 (base+Int.ofNat (6*m-1)) c.headB ownsA ownsB := by
    refine ⟨?_,crossEnd,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change c.state≠(1:Fin 2)
      rw [entry]
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨atFar.symm ▸ lease _ le_rfl,park⟩
      · rw [crossEnd]
        exact ⟨lease _ (Nat.sub_le _ _),park⟩
  let x : Configuration 2 (TexActualSuccessShiftA p a) b :=
    ⟨0,c.tapeA,c.tapeB,base+Int.ofNat (6*m-1),c.headB⟩
  have addr (i : Nat) (hi : i<6*m) : signedRulerAddress x.headA .left i=base+Int.ofNat (6*m-1-i) := by
    change base+((6*m-1:Nat):Int)+(-1)*(i:Int)=base+((6*m-1-i:Nat):Int)
    omega
  have sees (i : Nat) (hi : i<6*m) : texEpochSlotOneWindowCap (x.tapeA (signedRulerAddress x.headA .left i))=decide (i+1=6*m) := by
    rw [addr i hi]
    exact (cap _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have seekRun := texOriginalActualStageASeek (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left x rfl (6*m) spanPos sees
    ownsA ownsB park (fun i hi=>by rw [addr i hi]; exact lease _ (by omega))
  have pose : signedRulerAddress x.headA .left (6*m-1)=base := by
    rw [addr _ (by omega),Nat.sub_self]
    exact Int.add_zero _
  rw [pose] at seekRun
  have both := readOnlyBankAppend cross seek c 1 (6*m) (1:Fin 2) (0:Fin 2) (1:Fin 2)
    (base+Int.ofNat (6*m-1)) c.headB base c.headB ownsA ownsB crossRun seekRun spanPos
  let z : Configuration 2 (TexActualSuccessShiftA p a) b := ⟨0,c.tapeA,c.tapeB,base,c.headB⟩
  have eraseEnd : run erase z 1=⟨1,overwrite c.tapeA base (texEpochSlotOneWindowCapPut (c.tapeA base) false),c.tapeB,base,c.headB⟩ := by
    change step erase z=_
    unfold step
    dsimp only [erase,z,texOriginalActualStageNearErase]
    rw [ite_eq_left rfl,echo]
    simp only [Motion.delta,Int.add_zero]
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst pair erase (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    (phaseSpliceOldCfg 2 c) (1+6*m) (congrArg Configuration.state both.2.1) both.1
  have preR (t : Nat) (ht : t≤1+6*m) :
      R t=phaseSpliceOldCfg 2 (run pair (phaseSpliceOldCfg 2 c) t) := pre t ht
  have inlet : phaseSpliceView (0:Fin 2) (run pair (phaseSpliceOldCfg 2 c) (1+6*m))=z := by rw [both.2.1]; rfl
  have endExact : y=phaseSpliceNewCfg 4 (run erase z 1) := by
    have h := post 0
    rw [inlet] at h
    exact h
  have fields := texEpochSlotOneWindowCapPutFields (c.tapeA base) false
  have outside (v : Int) (hv : v≠base) : y.tapeA v=c.tapeA v := by
    rw [endExact,eraseEnd]
    change overwrite c.tapeA base (texEpochSlotOneWindowCapPut (c.tapeA base) false) v=c.tapeA v
    simp [overwrite,hv]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,outside,?_,grant⟩
  · intro t ht eq
    rw [preR t (by dsimp [paid] at ht; omega)] at eq
    have v := congrArg Fin.val eq
    change (run pair (phaseSpliceOldCfg 2 c) t).state.val=5 at v
    have bound := (run pair (phaseSpliceOldCfg 2 c) t).state.isLt
    omega
  · rw [endExact,eraseEnd]
    rfl
  · rw [endExact,eraseEnd]
    rfl
  · rw [endExact,eraseEnd]
    rfl
  · rw [endExact,eraseEnd]
    rfl
  · intro i hi
    by_cases near : i=0
    · subst i
      rw [show base+Int.ofNat 0=base from Int.add_zero _,endExact,eraseEnd]
      change texEpochSlotOneWindowCap (overwrite c.tapeA base (texEpochSlotOneWindowCapPut (c.tapeA base) false) base)=decide ((0:Nat)=6*m)
      simpa [overwrite] using fields.1.trans (decide_eq_false (Nat.ne_of_lt spanPos)).symm
    · have away : base+Int.ofNat i≠base := by
        change base+(i:Int)≠base
        omega
      rw [outside _ away,cap i hi]
      exact decide_eq_decide.mpr (by omega)
  · intro z
    by_cases near : z=base
    · subst z
      rw [endExact,eraseEnd]
      change stationarySlotOld (by decide : 0<2) (overwrite c.tapeA base (texEpochSlotOneWindowCapPut (c.tapeA base) false) base)=stationarySlotOld (by decide : 0<2) (c.tapeA base)
      simpa [overwrite] using fields.2
    · rw [outside z near]
  · intro t ht
    by_cases before : t≤1+6*m
    · rw [preR t before]; exact both.2.2 t before
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq]
      change ownsA y.headA ∧ ownsB y.headB
      rw [endExact,eraseEnd]
      change ownsA base ∧ ownsB c.headB
      have h:=lease 0 (Nat.zero_le _)
      rw [show base+Int.ofNat 0=base from Int.add_zero _] at h
      exact ⟨h,park⟩

end TwoTapes.Physical.Preparation
