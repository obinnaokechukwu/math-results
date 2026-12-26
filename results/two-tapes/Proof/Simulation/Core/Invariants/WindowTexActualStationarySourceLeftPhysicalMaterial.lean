module

public import WindowTexActualPhysicalStationaryStrokeAddressMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Two paid passes along a short A-ruler, each followed by an A-only
rewind. B travels left once per measured row and never steers the route. -/
def texStationarySourceLeftTable {a b : Nat} (low high : Fin a → Bool) : Table 5 a b :=
  fun q x y =>
    if q=0 then
      if high x then ⟨1,x,y,.stay,.left⟩ else ⟨0,x,y,.right,.left⟩
    else if q=1 then
      if low x then ⟨2,x,y,.stay,.stay⟩ else ⟨1,x,y,.left,.stay⟩
    else if q=2 then
      if high x then ⟨3,x,y,.stay,.left⟩ else ⟨2,x,y,.right,.left⟩
    else if q=3 then
      if low x then ⟨4,x,y,.stay,.stay⟩ else ⟨3,x,y,.left,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

private def texSourceLeftB (z : Int) (park : Bool) (t : Nat) : Int :=
  if park then z else z-Int.ofNat t

private theorem texSourceLeftStroke {a b : Nat} (T : Table 5 a b)
    (stop : Fin a → Bool) (back park : Bool) (q after : Fin 5)
    (c : Configuration 5 a b) (m : Nat) (positive : 0<m) (entry : c.state=q)
    (chart : ∀ i<m, stop (c.tapeA (texActualPhysicalStationaryStrokeAddr c.headA back i))=decide (i+1=m))
    (row : ∀ x y, T q x y=
      if stop x then ⟨after,x,y,.stay,if park then .stay else .left⟩
      else ⟨q,x,y,if back then .left else .right,if park then .stay else .left⟩) :
    ∀ t≤m, run T c t =
      ⟨if t=m then after else q,c.tapeA,c.tapeB,
        texActualPhysicalStationaryStrokeAddr c.headA back (min t (m-1)),texSourceLeftB c.headB park t⟩ := by
  have hold {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  intro t ht
  induction t with
  | zero =>
    cases c with
    | mk state tapeA tapeB headA headB =>
      change state=q at entry
      cases back <;> cases park <;>
        simp [run,texActualPhysicalStationaryStrokeAddr,texSourceLeftB,entry,show (0 : Nat)≠m by omega]
  | succ t ih =>
    have inside : t<m := by omega
    have before : t≤m-1 := by omega
    let x : Configuration 5 a b :=
      ⟨q,c.tapeA,c.tapeB,texActualPhysicalStationaryStrokeAddr c.headA back t,texSourceLeftB c.headB park t⟩
    have pose : run T c t=x := by
      simpa only [ite_eq_right (Nat.ne_of_lt inside),Nat.min_eq_left before] using ih (by omega)
    have mark : stop (x.tapeA x.headA)=decide (t+1=m) := chart t inside
    have nextRow : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨if t+1=m then after else q,x.tapeA x.headA,x.tapeB x.headB,
          if t+1=m then .stay else if back then .left else .right,if park then .stay else .left⟩ := by
      change T q (x.tapeA x.headA) (x.tapeB x.headB)=_
      rw [row,mark]
      by_cases final : t+1=m <;> simp [final]
    change step T (run T c t)=_
    rw [pose]
    unfold step
    dsimp only
    rw [nextRow]
    change (⟨_,overwrite x.tapeA x.headA (x.tapeA x.headA),
      overwrite x.tapeB x.headB (x.tapeB x.headB),
      x.headA+(if t+1=m then Motion.stay else if back then .left else .right).delta,
      x.headB+(if park then Motion.stay else .left).delta⟩ : Configuration 5 a b)=_
    rw [hold,hold]
    have bNext : x.headB+(if park then Motion.stay else .left).delta=texSourceLeftB c.headB park (t+1) := by
      change texSourceLeftB c.headB park t+_=_
      cases park <;> simp [texSourceLeftB,Motion.delta]; omega
    have aNext : x.headA+(if t+1=m then Motion.stay else if back then .left else .right).delta =
        texActualPhysicalStationaryStrokeAddr c.headA back (min (t+1) (m-1)) := by
      change texActualPhysicalStationaryStrokeAddr c.headA back t+_=
        texActualPhysicalStationaryStrokeAddr c.headA back (min (t+1) (m-1))
      by_cases final : t+1=m
      · have mEnd : min (t+1) (m-1)=t := by omega
        rw [mEnd]
        simp only [ite_eq_left final,Motion.delta,Int.add_zero]
      · have mNext : min (t+1) (m-1)=t+1 := Nat.min_eq_left (by omega)
        cases back <;> simp [final,mNext,texActualPhysicalStationaryStrokeAddr,Motion.delta] <;> omega
    rw [aNext,bNext]

/-- Relative clock of the reflected source-left route. Full words are
unchanged; this is a geometric address, not a virtual head-mark promise. -/
theorem texStationarySourceLeftMeasured {a b : Nat} (low high : Fin a → Bool)
    (c : Configuration 5 a b) (m : Nat) (positive : 0<m) (entry : c.state=0)
    (lowChart : ∀ i<m, low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<m, high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) :
    let R := run (texStationarySourceLeftTable low high) c
    (∀ t<4*m, (R t).state≠4) ∧
    R (4*m)=⟨4,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (2*m)⟩ := by
  intro R
  let T : Table 5 a b := texStationarySourceLeftTable low high
  let A := c.headA
  let B := c.headB
  let Ah := A+Int.ofNat (m-1)
  let B1 := B-Int.ofNat m
  let B2 := B1-Int.ofNat m
  let x₁ : Configuration 5 a b := ⟨1,c.tapeA,c.tapeB,Ah,B1⟩
  let x₂ : Configuration 5 a b := ⟨2,c.tapeA,c.tapeB,A,B1⟩
  let x₃ : Configuration 5 a b := ⟨3,c.tapeA,c.tapeB,Ah,B2⟩
  let x₄ : Configuration 5 a b := ⟨4,c.tapeA,c.tapeB,A,B2⟩
  have addRun (x : Configuration 5 a b) (j t : Nat) :
      run T x (j+t)=run T (run T x j) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change step T (run T x (j+t))=step T (run T (run T x j) t)
      rw [ih]
  have backwards (i : Nat) (hi : i<m) :
      low (c.tapeA (texActualPhysicalStationaryStrokeAddr Ah true i))=decide (i+1=m) := by
    have bound : i≤m-1 := by omega
    have addr : texActualPhysicalStationaryStrokeAddr Ah true i=A+Int.ofNat (m-1-i) := by
      change A+Int.ofNat (m-1)-Int.ofNat i=A+Int.ofNat (m-1-i)
      have eq := Int.natCast_sub bound
      change Int.ofNat (m-1-i)=Int.ofNat (m-1)-Int.ofNat i at eq
      rw [eq]
      omega
    rw [addr,lowChart _ (by omega)]
    by_cases endHere : i+1=m
    · have z : m-1-i=0 := by omega
      simp only [decide_eq_true z,decide_eq_true endHere]
    · have nz : m-1-i≠0 := by omega
      simp only [decide_eq_false nz,decide_eq_false endHere]
  have backEnd : texActualPhysicalStationaryStrokeAddr Ah true (m-1)=A := by
    change A+Int.ofNat (m-1)-Int.ofNat (m-1)=A
    omega
  have row₀ (x : Fin a) (y : Fin b) :
      T 0 x y=if high x then ⟨1,x,y,.stay,.left⟩ else ⟨0,x,y,.right,.left⟩ := by
    simp [T,texStationarySourceLeftTable]
  have row₁ (x : Fin a) (y : Fin b) :
      T 1 x y=if low x then ⟨2,x,y,.stay,.stay⟩ else ⟨1,x,y,.left,.stay⟩ := by
    simp [T,texStationarySourceLeftTable,show (1 : Fin 5)≠0 by decide]
  have row₂ (x : Fin a) (y : Fin b) :
      T 2 x y=if high x then ⟨3,x,y,.stay,.left⟩ else ⟨2,x,y,.right,.left⟩ := by
    simp [T,texStationarySourceLeftTable,show (2 : Fin 5)≠0 by decide,show (2 : Fin 5)≠1 by decide]
  have row₃ (x : Fin a) (y : Fin b) :
      T 3 x y=if low x then ⟨4,x,y,.stay,.stay⟩ else ⟨3,x,y,.left,.stay⟩ := by
    simp [T,texStationarySourceLeftTable,show (3 : Fin 5)≠0 by decide,
      show (3 : Fin 5)≠1 by decide,show (3 : Fin 5)≠2 by decide]
  have orb₀ := texSourceLeftStroke T high false false 0 1 c m positive entry highChart row₀
  have orb₁ := texSourceLeftStroke T low true true 1 2 x₁ m positive rfl backwards row₁
  have orb₂ := texSourceLeftStroke T high false false 2 3 x₂ m positive rfl highChart row₂
  have orb₃ := texSourceLeftStroke T low true true 3 4 x₃ m positive rfl backwards row₃
  have loMin : min m (m-1)=m-1 := Nat.min_eq_right (Nat.sub_le _ _)
  have p₁ : run T c m=x₁ := by
    rw [orb₀ m (Nat.le_refl _),loMin]
    simp only [ite_true]; rfl
  have p₂ : run T c (m+m)=x₂ := by
    rw [addRun,p₁,orb₁ m (Nat.le_refl _),loMin]
    simp only [ite_true]
    change (⟨2,c.tapeA,c.tapeB,texActualPhysicalStationaryStrokeAddr Ah true (m-1),B1⟩ : Configuration 5 a b)=x₂
    rw [backEnd]
  have p₃ : run T c (m+m+m)=x₃ := by
    rw [addRun,p₂,orb₂ m (Nat.le_refl _),loMin]
    simp only [ite_true]; rfl
  have p₄ : run T c (m+m+m+m)=x₄ := by
    rw [addRun,p₃,orb₃ m (Nat.le_refl _),loMin]
    simp only [ite_true]
    change (⟨4,c.tapeA,c.tapeB,texActualPhysicalStationaryStrokeAddr Ah true (m-1),B2⟩ : Configuration 5 a b)=x₄
    rw [backEnd]
  constructor
  · intro t ht
    change (run T c t).state≠4
    by_cases early : t<m
    · rw [orb₀ t (Nat.le_of_lt early)]
      exact fun bad => (by decide : (0 : Fin 5)≠4) ((ite_eq_right (Nat.ne_of_lt early)).symm.trans bad)
    · by_cases middle : t<m+m
      · let u := t-m
        have clock : t=m+u := by dsimp only [u]; omega
        have before : u<m := by dsimp only [u]; omega
        rw [clock,addRun,p₁,orb₁ u (Nat.le_of_lt before)]
        exact fun bad => (by decide : (1 : Fin 5)≠4) ((ite_eq_right (Nat.ne_of_lt before)).symm.trans bad)
      · by_cases later : t<m+m+m
        · let u := t-(m+m)
          have clock : t=m+m+u := by dsimp only [u]; omega
          have before : u<m := by dsimp only [u]; omega
          rw [clock,addRun,p₂,orb₂ u (Nat.le_of_lt before)]
          exact fun bad => (by decide : (2 : Fin 5)≠4) ((ite_eq_right (Nat.ne_of_lt before)).symm.trans bad)
        · let u := t-(m+m+m)
          have clock : t=m+m+m+u := by dsimp only [u]; omega
          have before : u<m := by dsimp only [u]; omega
          rw [clock,addRun,p₃,orb₃ u (Nat.le_of_lt before)]
          exact fun bad => (by decide : (3 : Fin 5)≠4) ((ite_eq_right (Nat.ne_of_lt before)).symm.trans bad)
  · change run T c (4*m)=_
    rw [show 4*m=m+m+m+m by omega,p₄]
    have bEnd : B2=B-Int.ofNat (2*m) := by
      change B-Int.ofNat m-Int.ofNat m=B-Int.ofNat (2*m)
      have cast : Int.ofNat (2*m)=Int.ofNat m+Int.ofNat m := by
        rw [show 2*m=m+m by omega]
        rfl
      rw [cast]
      omega
    exact congrArg (fun z => (⟨4,c.tapeA,c.tapeB,A,z⟩ : Configuration 5 a b)) bEnd

end TwoTapes.Physical.Preparation
