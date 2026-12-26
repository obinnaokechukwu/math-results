module
public import WindowTexUnitFiveRecordRoundRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texUnitReadMemory {b : Nat} (t : Nat) (initial physical : Fin 5 → Fin b) :
    Fin 5 → Fin b := fun i => if i.val<t then physical i else initial i

def texUnitWrittenTape {b : Nat} (edit : Fin b → Fin b → Fin 5 → Fin b)
    (center : Fin b) (C : Int) (old : Int → Fin b) : Nat → Int → Fin b
  | 0 => old
  | j+1 =>
    if h : j<5 then
      let i : Fin 5 := ⟨4-j,by omega⟩
      let z := C+Int.ofNat i.val
      overwrite (texUnitWrittenTape edit center C old j) z (edit center (old z) i)
    else texUnitWrittenTape edit center C old j

/-- Exact local read then write replay. `seed` is the actual reached
configuration passed to the mounted bank, with state reset to its
installed read entry; all words are drawn from its original B tape. -/
theorem texUnitFiveRecordReplay {q a b k g : Nat}
    (E : TexUnitRecordState b ≃ Fin q)
    (symbol : Fin b → Fin k → Fin g)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (command : (Fin k → Fin g) → Fin k → Fin g × Motion)
    (seed : Configuration q a b) (initial : Fin 5 → Fin b)
    (entry : seed.state=texUnitReadMode E 0 initial) :
    let bank := texUnitFiveRecordTable (a:=a) E symbol putRecord command
    let R := run bank seed
    let A := seed.headA
    let C := seed.headB
    let physical := fun i : Fin 5 => seed.tapeB (C+Int.ofNat i.val)
    let edit := texUnitSingleRoundRecord symbol putRecord command
    (∀ t (h : t≤5), R t=
      ⟨E (.inl (⟨t,by omega⟩,texUnitReadMemory t initial physical)),
        seed.tapeA,seed.tapeB,A,C+Int.ofNat (min t 4)⟩) ∧
    (∀ j (_h : j≤5), R (5+j)=
      ⟨if live : j<5 then texUnitWriteMode E ⟨j,live⟩ physical else texUnitReturned E,
        seed.tapeA,texUnitWrittenTape edit (physical 2) C seed.tapeB j,A,
        C+Int.ofNat (4-j)⟩) ∧
    (∀ t<10, (R t).state≠texUnitReturned E) ∧
    (R 10).state=texUnitReturned E ∧ (R 10).headA=A ∧ (R 10).headB=C := by
  intro bank R A C physical edit
  have self {n : Nat} (tape : Int → Fin n) (z : Int) :
      overwrite tape z (tape z)=tape := by
    funext x
    by_cases h : x=z <;> simp [overwrite,h]
  have read (t : Nat) (h : t≤5) : R t=
      ⟨E (.inl (⟨t,by omega⟩,texUnitReadMemory t initial physical)),
        seed.tapeA,seed.tapeB,A,C+Int.ofNat (min t 4)⟩ := by
    induction t with
    | zero =>
      have mem : texUnitReadMemory 0 initial physical=initial := by
        funext i
        simp [texUnitReadMemory]
      cases seed with
      | mk state tapeA tapeB headA headB =>
        have atStart : state=texUnitReadMode E 0 initial := entry
        change (⟨state,tapeA,tapeB,headA,headB⟩ : Configuration q a b)=
          ⟨E (.inl (⟨0,by decide⟩,texUnitReadMemory 0 initial physical)),
            tapeA,tapeB,headA,headB+(0 : Int)⟩
        rw [mem,Int.add_zero,atStart]; rfl
    | succ t ih =>
      have live : t<5 := by omega
      have old := ih (by omega)
      let i : Fin 5 := ⟨t,live⟩
      have advance :
          texUnitSetRecord (texUnitReadMemory t initial physical) i (physical i)=
            texUnitReadMemory (t+1) initial physical := by
        funext j
        by_cases hji : j=i
        · subst j
          simp [texUnitSetRecord,texUnitReadMemory,i]
        · have hn : j.val≠t := fun eq => hji (Fin.ext eq)
          have lt : j.val<t+1 ↔ j.val<t := by omega
          simp only [texUnitSetRecord, ite_eq_right hji,texUnitReadMemory,lt]
      have atMin : min t 4=t := Nat.min_eq_left (by omega)
      change step bank (R t)=_
      rw [old]
      change step (texUnitFiveRecordTable E symbol putRecord command) _=_
      unfold step texUnitFiveRecordTable
      dsimp only
      rw [E.symm_apply_apply]
      dsimp only
      rw [dite_eq_left live]
      dsimp only
      rw [self,self,atMin]
      change (⟨E (.inl (⟨t+1,by omega⟩,
          texUnitSetRecord (texUnitReadMemory t initial physical) i (physical i))),
          seed.tapeA,seed.tapeB,A+0,
          C+Int.ofNat t+(if t=4 then Motion.stay else Motion.right).delta⟩ :
          Configuration q a b)=_
      rw [advance,Int.add_zero]
      have addr : C+Int.ofNat t+(if t=4 then Motion.stay else Motion.right).delta=
          C+Int.ofNat (min (t+1) 4) := by
        by_cases last : t=4
        · subst t
          change C+(4 : Int)+0=C+4
          exact Int.add_zero _
        · rw [ite_eq_right last,Nat.min_eq_left (by omega : t+1≤4)]
          change C+Int.ofNat t+1=C+Int.ofNat (t+1)
          have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
          rw [cast]
          omega
      rw [addr]
  have full : texUnitReadMemory 5 initial physical=physical := by
    funext i
    exact ite_eq_left i.isLt
  have write (j : Nat) (h : j≤5) : R (5+j)=
      ⟨if live : j<5 then texUnitWriteMode E ⟨j,live⟩ physical else texUnitReturned E,
        seed.tapeA,texUnitWrittenTape edit (physical 2) C seed.tapeB j,A,
        C+Int.ofNat (4-j)⟩ := by
    induction j with
    | zero =>
      have h5 := read 5 (Nat.le_refl _)
      rw [full] at h5
      exact h5
    | succ j ih =>
      have live : j<5 := by omega
      have old := ih (by omega)
      rw [dite_eq_left live] at old
      let i : Fin 5 := ⟨4-j,by omega⟩
      have notYet (v : Nat) (hv : v≤j) :
          texUnitWrittenTape edit (physical 2) C seed.tapeB v (C+Int.ofNat i.val)=
            seed.tapeB (C+Int.ofNat i.val) := by
        induction v with
        | zero => rfl
        | succ v iv =>
          have hv' : v<5 := by omega
          rw [texUnitWrittenTape,dite_eq_left hv']
          have away : C+Int.ofNat i.val≠C+Int.ofNat (4-v) := by
            change C+((4-j : Nat) : Int)≠C+((4-v : Nat) : Int)
            omega
          have unchanged : overwrite (texUnitWrittenTape edit (physical 2) C seed.tapeB v)
              (C+Int.ofNat (4-v)) (edit (physical 2) (seed.tapeB (C+Int.ofNat (4-v)))
                ⟨4-v,by omega⟩) (C+Int.ofNat i.val)=
              texUnitWrittenTape edit (physical 2) C seed.tapeB v (C+Int.ofNat i.val) := by
            simp only [overwrite,ite_eq_right away]
          rw [unchanged]
          exact iv (by omega)
      have scan := notYet j (Nat.le_refl _)
      change step bank (R (5+j))=_
      rw [old]
      change step (texUnitFiveRecordTable E symbol putRecord command) _=_
      unfold step texUnitFiveRecordTable texUnitWriteMode
      dsimp only
      rw [E.symm_apply_apply]
      dsimp only
      have outside : ¬(5+j<5) := by omega
      rw [dite_eq_right outside]
      dsimp only
      rw [self]
      change (⟨_,seed.tapeA,overwrite (texUnitWrittenTape edit (physical 2) C seed.tapeB j)
          (C+Int.ofNat i.val)
          (edit (physical 2)
            (texUnitWrittenTape edit (physical 2) C seed.tapeB j (C+Int.ofNat i.val))
            ⟨9-(5+j),by omega⟩),A+0,
        C+Int.ofNat (4-j)+(if 5+j=9 then Motion.stay else Motion.left).delta⟩ :
        Configuration q a b)=_
      have col : (⟨9-(5+j),by omega⟩ : Fin 5)=i := Fin.ext (by change 9-(5+j)=4-j; omega)
      rw [col,scan,Int.add_zero,texUnitWrittenTape,dite_eq_left live]
      by_cases last : j=4
      · subst j
        rw [dite_eq_left (show 5+4=9 by decide),
          ite_eq_left (show 5+4=9 by decide),dite_eq_right (show ¬4+1<5 by decide)]
        change (⟨texUnitReturned E,seed.tapeA,_,A,C+(0 : Int)+0⟩ : Configuration q a b)=
          ⟨texUnitReturned E,seed.tapeA,_,A,C+(0 : Int)⟩
        rw [Int.add_zero]
      · have notEnd : 5+j≠9 := by omega
        have again : j+1<5 := by omega
        rw [dite_eq_right notEnd,ite_eq_right notEnd,dite_eq_left again]
        have address : C+Int.ofNat (4-j)+Motion.left.delta=C+Int.ofNat (4-(j+1)) := by
          change C+((4-j : Nat) : Int)-1=C+((4-(j+1) : Nat) : Int)
          omega
        rw [address]; rfl
  refine ⟨read,write,?_,?_,?_,?_⟩
  · intro t before equal
    by_cases h : t≤5
    · have eq : E (.inl (⟨t,by omega⟩,texUnitReadMemory t initial physical))=E (.inr ()) :=
        (congrArg (fun w : Configuration q a b => w.state) (read t h)).symm.trans equal
      have impossible := E.injective eq
      cases impossible
    · let j := t-5
      have jt : 5+j=t := by omega
      have live : j<5 := by omega
      have eq := congrArg (fun w : Configuration q a b => w.state) (write j (by omega))
      change (R (5+j)).state=(if h : j<5 then texUnitWriteMode E ⟨j,h⟩ physical else texUnitReturned E) at eq
      rw [jt,dite_eq_left live] at eq
      have impossible := E.injective (eq.symm.trans equal)
      cases impossible
  · exact congrArg (fun w : Configuration q a b => w.state) (write 5 (Nat.le_refl _))
  · have atEnd := congrArg (fun w : Configuration q a b => w.headA) (write 5 (Nat.le_refl _))
    exact atEnd
  · have atEnd := congrArg (fun w : Configuration q a b => w.headB) (write 5 (Nat.le_refl _))
    change (R 10).headB=C+(0 : Int) at atEnd
    rwa [Int.add_zero] at atEnd

/-- Entire raw words outside the five B addresses are never changed. -/
theorem texUnitWrittenTapeOutside {b : Nat}
    (edit : Fin b → Fin b → Fin 5 → Fin b) (center : Fin b)
    (C : Int) (old : Int → Fin b) (j : Nat) (z : Int)
    (outside : ∀ i : Fin 5, z≠C+Int.ofNat i.val) :
    texUnitWrittenTape edit center C old j z=old z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [texUnitWrittenTape]
    by_cases live : j<5
    · rw [dite_eq_left live]
      dsimp only
      have off : z≠C+Int.ofNat (4-j) := outside ⟨4-j,by omega⟩
      simpa only [overwrite,ite_eq_right off] using ih
    · rw [dite_eq_right live]
      exact ih

/-- Every written field has the exact original-coordinate edit. The
unvisited prefix retains the literal old word until its paid tick. -/
theorem texUnitWrittenTapeAt {b : Nat}
    (edit : Fin b → Fin b → Fin 5 → Fin b) (center : Fin b)
    (C : Int) (old : Int → Fin b) (j : Nat) (cap : j≤5) (i : Fin 5) :
    texUnitWrittenTape edit center C old j (C+Int.ofNat i.val)=
      if 4-i.val<j then edit center (old (C+Int.ofNat i.val)) i
        else old (C+Int.ofNat i.val) := by
  induction j with
  | zero => simp [texUnitWrittenTape]
  | succ j ih =>
    have small : j<5 := by omega
    have iCap := i.isLt
    rw [texUnitWrittenTape,dite_eq_left small]
    dsimp only
    by_cases here : i.val=4-j
    · have which : (⟨4-j,by omega⟩ : Fin 5)=i := Fin.ext here.symm
      have paid : 4-i.val<j+1 := by omega
      rw [which]
      have sameAddress : C+Int.ofNat i.val=C+Int.ofNat (4-j) :=
        congrArg (fun n : Nat => C+Int.ofNat n) here
      simp only [overwrite,ite_eq_left sameAddress,ite_eq_left paid]
      rw [←sameAddress]
    · have off : C+Int.ofNat i.val≠C+Int.ofNat (4-j) := by
        change C+(i.val : Int)≠C+((4-j : Nat) : Int)
        omega
      have stepSame : 4-i.val<j+1 ↔ 4-i.val<j := by omega
      rw [show overwrite (texUnitWrittenTape edit center C old j)
          (C+Int.ofNat (4-j)) (edit center (old (C+Int.ofNat (4-j))) ⟨4-j,by omega⟩)
          (C+Int.ofNat i.val)=texUnitWrittenTape edit center C old j (C+Int.ofNat i.val) by
        simp only [overwrite,ite_eq_right off]]
      simpa only [stepSame] using ih (by omega)

/-- Protected decoded components are preserved even on a cell whose
owned virtual record component actually changes. -/
theorem texUnitWrittenTapeProtected {b d : Nat}
    (edit : Fin b → Fin b → Fin 5 → Fin b) (center : Fin b)
    (C : Int) (old : Int → Fin b) (keep : Fin b → Fin d)
    (ownedOnly : ∀ i w, keep (edit center w i)=keep w) (j : Nat) (z : Int) :
    keep (texUnitWrittenTape edit center C old j z)=keep (old z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [texUnitWrittenTape]
    by_cases live : j<5
    · rw [dite_eq_left live]
      dsimp only
      by_cases here : z=C+Int.ofNat (4-j)
      · subst z
        simp only [overwrite,ite_true]
        exact ownedOnly _ _
      · simpa only [overwrite,ite_eq_right here] using ih
    · rw [dite_eq_right live]
      exact ih

end TwoTapes.Physical.Preparation
