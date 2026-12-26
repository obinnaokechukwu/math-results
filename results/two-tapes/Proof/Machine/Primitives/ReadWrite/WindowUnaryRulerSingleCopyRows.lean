module

public import WindowUnaryRulerSingleCopyCore

public section

namespace TwoTapes.Physical.Preparation

theorem rulerSingleCopyReadRow {a b p : Nat} (D : RulerDoubleCodec a b p)
    (q : Fin 2) (x : Fin a) (y : Fin b) (t m : Nat)
    (active : q=0) (low : D.lowA x=decide (t=0)) (high : D.highA x=decide (t+1=m)) :
    rulerSingleCopyTable D q x y =
      ⟨(if t+1=m then 1 else 0),x,D.putB y (decide (t=0)) (decide (t+1=m)),
        (if t+1=m then .stay else .right),(if t+1=m then .stay else .right)⟩ := by
  by_cases last : t+1=m
  · have observed : D.highA x=true := high.trans (by simp [last])
    have tested : decide (t+1=m)=true := high.symm.trans observed
    simp only [rulerSingleCopyTable,active,ite_true,low,observed,ite_eq_left last,tested]
  · have observed : D.highA x=false := high.trans (by simp [last])
    have tested : decide (t+1=m)=false := high.symm.trans observed
    simp only [rulerSingleCopyTable,active,ite_true,low,observed,Bool.false_eq_true,ite_false,ite_eq_right last,tested]

theorem rulerSingleCopyMove (root : Int) (t m : Nat) (active : t<m) :
    root+Int.ofNat t+(if t+1=m then Motion.stay else .right).delta=
      root+Int.ofNat (min (t+1) (m-1)) := by
  by_cases last : t+1=m
  · have h : min (t+1) (m-1)=t := by
      rw [show m-1=t by omega,Nat.min_eq_right (by omega)]
    rw [ite_eq_left last,h,show Motion.stay.delta=0 from rfl,Int.add_zero]
  · have h : min (t+1) (m-1)=t+1 := Nat.min_eq_left (by omega)
    have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
    rw [ite_eq_right last,h,show Motion.right.delta=1 from rfl,cast,Int.add_assoc]

end TwoTapes.Physical.Preparation
