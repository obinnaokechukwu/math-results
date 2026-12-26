module
public import WindowTexActualStationarySourceLeftPhysicalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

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

theorem texStationarySourceLeftEveryPaidVisit {a b : Nat} (low high : Fin a → Bool)
    (c : Configuration 5 a b) (m : Nat) (positive : 0<m) (entry : c.state=0)
    (lowChart : ∀ i<m, low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (highChart : ∀ i<m, high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) :
    let R := run (texStationarySourceLeftTable low high) c
    ∀ t≤4*m, c.headA≤(R t).headA ∧
      (R t).headA≤c.headA+Int.ofNat (m-1) ∧
      c.headB-Int.ofNat (2*m)≤(R t).headB ∧ (R t).headB≤c.headB ∧
      (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB := by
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
  have minBound (v : Nat) : Int.ofNat (min v (m-1))≤Int.ofNat (m-1) := by
    exact Int.ofNat_le.mpr (Nat.min_le_right v (m-1))
  have interval (cfg : Configuration 5 a b) :
      (A≤cfg.headA ∧ cfg.headA≤Ah ∧ B2≤cfg.headB ∧ cfg.headB≤B ∧
      cfg.tapeA=c.tapeA ∧ cfg.tapeB=c.tapeB) ↔
      (c.headA≤cfg.headA ∧ cfg.headA≤c.headA+Int.ofNat (m-1) ∧
      c.headB-Int.ofNat (2*m)≤cfg.headB ∧ cfg.headB≤c.headB ∧
      cfg.tapeA=c.tapeA ∧ cfg.tapeB=c.tapeB) := by
    have bEnd : B2=c.headB-Int.ofNat (2*m) := by
      change c.headB-Int.ofNat m-Int.ofNat m=c.headB-Int.ofNat (2*m)
      rw [show 2*m=m+m by omega]
      have cast : Int.ofNat (m+m)=Int.ofNat m+Int.ofNat m := Int.natCast_add m m
      rw [cast]
      omega
    rw [bEnd]
  have mNonneg : (0:Int)≤Int.ofNat m := Int.ofNat_le.mpr (Nat.zero_le m)
  intro t ht
  apply (interval (run T c t)).mp
  by_cases first : t<m
  · rw [orb₀ t (Nat.le_of_lt first)]
    have cap := minBound t
    have nonneg : (0:Int)≤Int.ofNat (min t (m-1)) := Int.ofNat_le.mpr (Nat.zero_le _)
    have bcap : Int.ofNat t≤Int.ofNat m := Int.ofNat_le.mpr (Nat.le_of_lt first)
    have bnonneg : (0:Int)≤Int.ofNat t := Int.ofNat_le.mpr (Nat.zero_le _)
    simp only [texActualPhysicalStationaryStrokeAddr,texSourceLeftB,Bool.false_eq_true,ite_false]
    dsimp [A,Ah,B,B1,B2]
    refine ⟨?_,?_,?_,?_,by decide⟩
    · change c.headA≤c.headA+Int.ofNat (min t (m-1))
      omega
    · change c.headA+Int.ofNat (min t (m-1))≤c.headA+Int.ofNat (m-1)
      omega
    · change c.headB-Int.ofNat m-Int.ofNat m≤c.headB-Int.ofNat t
      omega
    · change c.headB-Int.ofNat t≤c.headB
      omega
  · by_cases second : t<m+m
    · let v := t-m
      have same : t=m+v := by dsimp [v]; omega
      have capv : v≤m := by dsimp [v]; omega
      rw [same,addRun,p₁,orb₁ v capv]
      have cap := minBound v
      have nonneg : (0:Int)≤Int.ofNat (min v (m-1)) := Int.ofNat_le.mpr (Nat.zero_le _)
      simp only [texActualPhysicalStationaryStrokeAddr,texSourceLeftB,ite_true]
      dsimp [x₁,A,Ah,B,B1,B2]
      refine ⟨?_,?_,?_,?_,rfl,rfl⟩
      · change c.headA≤c.headA+Int.ofNat (m-1)-Int.ofNat (min v (m-1))
        omega
      · change c.headA+Int.ofNat (m-1)-Int.ofNat (min v (m-1))≤c.headA+Int.ofNat (m-1)
        omega
      · change c.headB-Int.ofNat m-Int.ofNat m≤c.headB-Int.ofNat m
        omega
      · change c.headB-Int.ofNat m≤c.headB
        omega
    · by_cases third : t<m+m+m
      · let v := t-(m+m)
        have same : t=m+m+v := by dsimp [v]; omega
        have capv : v≤m := by dsimp [v]; omega
        rw [same,addRun,p₂,orb₂ v capv]
        have cap := minBound v
        have nonneg : (0:Int)≤Int.ofNat (min v (m-1)) := Int.ofNat_le.mpr (Nat.zero_le _)
        have bcap : Int.ofNat v≤Int.ofNat m := Int.ofNat_le.mpr (capv)
        have bnonneg : (0:Int)≤Int.ofNat v := Int.ofNat_le.mpr (Nat.zero_le _)
        simp only [texActualPhysicalStationaryStrokeAddr,texSourceLeftB,Bool.false_eq_true,ite_false]
        dsimp [x₂,A,Ah,B,B1,B2]
        refine ⟨?_,?_,?_,?_,rfl,rfl⟩
        · change c.headA≤c.headA+Int.ofNat (min v (m-1))
          omega
        · change c.headA+Int.ofNat (min v (m-1))≤c.headA+Int.ofNat (m-1)
          omega
        · change c.headB-Int.ofNat m-Int.ofNat m≤c.headB-Int.ofNat m-Int.ofNat v
          omega
        · change c.headB-Int.ofNat m-Int.ofNat v≤c.headB
          omega
      · let v := t-(m+m+m)
        have same : t=m+m+m+v := by dsimp [v]; omega
        have capv : v≤m := by dsimp [v]; omega
        rw [same,addRun,p₃,orb₃ v capv]
        have cap := minBound v
        have nonneg : (0:Int)≤Int.ofNat (min v (m-1)) := Int.ofNat_le.mpr (Nat.zero_le _)
        simp only [texActualPhysicalStationaryStrokeAddr,texSourceLeftB,ite_true]
        dsimp [x₃,A,Ah,B,B1,B2]
        refine ⟨?_,?_,?_,?_,rfl,rfl⟩
        · change c.headA≤c.headA+Int.ofNat (m-1)-Int.ofNat (min v (m-1))
          omega
        · change c.headA+Int.ofNat (m-1)-Int.ofNat (min v (m-1))≤c.headA+Int.ofNat (m-1)
          omega
        · change c.headB-Int.ofNat m-Int.ofNat m≤c.headB-Int.ofNat m-Int.ofNat m
          omega
        · change c.headB-Int.ofNat m-Int.ofNat m≤c.headB
          omega

end TwoTapes.Physical.Preparation
