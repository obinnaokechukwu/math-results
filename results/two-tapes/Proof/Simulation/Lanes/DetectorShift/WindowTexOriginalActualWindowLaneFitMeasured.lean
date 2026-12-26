module
public import WindowTexOriginalActualSignAuthorRead
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalWindowFitPhase (lo hi t : Nat) : Fin 3 :=
  if t≤lo then 0 else if t≤hi then 1 else 2

def texOriginalWindowFitMode (phase : Fin 3) (good : Bool) : Fin 8 :=
  ⟨2*phase.val+(if good then 1 else 0),by have p:=phase.isLt; split <;> omega⟩

def texOriginalWindowFitNextPhase (phase : Fin 3) (boundary : Bool) : Fin 3 :=
  if boundary then if phase=0 then 1 else 2 else phase

def texOriginalWindowFitInside (phase : Fin 3) (boundary : Bool) : Bool :=
  decide (phase=1) || (decide (phase=0) && boundary)

def texOriginalWindowFitFinished (pass : Bool) : Fin 8 := if pass then 7 else 6

/-- Read the actual independent two boundary markers and true
logical head mark in a fixed eight-state table. The first boundary
is included (even if it has the head); the second is also included.
The whole W is read before the result, with all data/marks echoed.
Neither a nor the physical index is stored in finite control. -/
def texOriginalWindowFitRows {a b : Nat} (boundary actualHead wall : Fin b→Bool) : Table 8 a b :=
  fun q x y=>if live:q.val<6 then
    let phase : Fin 3 := ⟨q.val/2,by omega⟩
    let good := decide (q.val%2=1)
    let mark := boundary y
    let now := good || (actualHead y && texOriginalWindowFitInside phase mark)
    ⟨if wall y then texOriginalWindowFitFinished now else texOriginalWindowFitMode (texOriginalWindowFitNextPhase phase mark) now,
      x,y,.stay,if wall y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalWindowFitModeRow {a b : Nat} (boundary actualHead wall : Fin b→Bool)
    (phase : Fin 3) (good : Bool) (x : Fin a) (y : Fin b) :
    let now := good || (actualHead y && texOriginalWindowFitInside phase (boundary y))
    texOriginalWindowFitRows boundary actualHead wall (texOriginalWindowFitMode phase good) x y=
      ⟨if wall y then texOriginalWindowFitFinished now else texOriginalWindowFitMode (texOriginalWindowFitNextPhase phase (boundary y)) now,
        x,y,.stay,if wall y then .stay else .right⟩ := by
  intro now
  have live : (texOriginalWindowFitMode phase good).val<6 := by
    have p:=phase.isLt
    cases good <;> change 2*phase.val+(if _ then 1 else 0)<6 <;> simp <;> omega
  have ph (h : (texOriginalWindowFitMode phase good).val/2<3) :
      (⟨(texOriginalWindowFitMode phase good).val/2,h⟩ : Fin 3)=phase := by
    apply Fin.ext
    cases good
    · change (2*phase.val+0)/2=phase.val
      omega
    · change (2*phase.val+1)/2=phase.val
      omega
  have gd : decide ((texOriginalWindowFitMode phase good).val%2=1)=good := by
    cases good <;> simp [texOriginalWindowFitMode]
  unfold texOriginalWindowFitRows
  rw [dite_eq_left live]
  dsimp only
  rw [ph,gd]

private theorem texOriginalFitPhaseStep (lo hi t : Nat) (order : lo<hi) :
    texOriginalWindowFitNextPhase (texOriginalWindowFitPhase lo hi t) (decide (t=lo∨t=hi))=
      texOriginalWindowFitPhase lo hi (t+1) ∧
    texOriginalWindowFitInside (texOriginalWindowFitPhase lo hi t) (decide (t=lo∨t=hi))=decide (lo≤t∧t≤hi) := by
  by_cases before : t<lo
  · have h1 : t≤lo := by omega
    have h2 : t+1≤lo := by omega
    have ne1 : t≠lo := by omega
    have ne2 : t≠hi := by omega
    have outside : ¬(lo≤t∧t≤hi) := by omega
    simp [texOriginalWindowFitNextPhase,texOriginalWindowFitPhase,texOriginalWindowFitInside,h1,h2,ne1,ne2,outside]
  · by_cases low : t=lo
    · subst t
      have h : ¬lo+1≤lo := by omega
      have h' : lo+1≤hi := by omega
      simp [texOriginalWindowFitNextPhase,texOriginalWindowFitPhase,texOriginalWindowFitInside,h,h',Nat.le_of_lt order]
    · have h1 : ¬t≤lo := by omega
      by_cases middle : t<hi
      · have h2 : t≤hi := by omega
        have h3 : t+1≤hi := by omega
        have h4 : ¬t+1≤lo := by omega
        have h5 : lo≤t := by omega
        have ne : t≠hi := by omega
        simp [texOriginalWindowFitNextPhase,texOriginalWindowFitPhase,texOriginalWindowFitInside,h1,h2,h3,h4,h5,low,ne]
      · by_cases high : t=hi
        · subst t
          have no1 : ¬hi≤lo := by omega
          have no2 : ¬hi+1≤lo := by omega
          have no3 : ¬hi+1≤hi := by omega
          simp [texOriginalWindowFitNextPhase,texOriginalWindowFitPhase,texOriginalWindowFitInside,no1,no2,no3,Nat.le_of_lt order]
        · have no2 : ¬t≤hi := by omega
          have no3 : ¬t+1≤hi := by omega
          have no4 : ¬t+1≤lo := by omega
          have outside : ¬(lo≤t∧t≤hi) := by omega
          simp [texOriginalWindowFitNextPhase,texOriginalWindowFitPhase,texOriginalWindowFitInside,h1,no2,no3,no4,low,high]

private theorem texOriginalFitGoodStep (lo hi q t : Nat) :
    (decide (lo≤q∧q≤hi∧q<t) || (decide (t=q) && decide (lo≤t∧t≤hi)))=
      decide (lo≤q∧q≤hi∧q<t+1) := by
  by_cases fit : lo≤q∧q≤hi
  · obtain ⟨le1,le2⟩ := fit
    by_cases past : q<t
    · have next : q<t+1 := by omega
      simp [le1,le2,past,next]
    · by_cases equal : t=q
      · subst t
        simp [le1,le2]
      · have noNext : ¬q<t+1 := by omega
        simp [le1,le2,past,equal,noNext]
  · by_cases equal : t=q
    · subst t
      simp [fit]
    · have noPast : ¬(lo≤q∧q≤hi∧q<t) := by omega
      have noNext : ¬(lo≤q∧q≤hi∧q<t+1) := by omega
      simp [noPast,noNext,equal]

/-- Exact physical test of the inclusive interval in the current
sign-oriented W. With true boundary authors at 2m+a and 4m+a,
this is precisely the lane of the original next-center test.
Only the actual reached control 6/7 is a fail/pass; all tapes
and both actual addresses are known on every visited prefix. -/
theorem texOriginalActualWindowLaneFitMeasured {a b : Nat}
    (boundary actualHead wall : Fin b→Bool)
    (c : Configuration 8 a b) (entry : c.state=0)
    (m advance q : Nat) (mp : 0<m) (adv : advance≤m) (headIn : q≤6*m)
    (boundChart : ∀ i≤6*m,boundary (c.tapeB (c.headB+Int.ofNat i))=
      decide (i=2*m+advance∨i=4*m+advance))
    (headChart : ∀ i≤6*m,actualHead (c.tapeB (c.headB+Int.ofNat i))=decide (i=q))
    (wallChart : ∀ i≤6*m,wall (c.tapeB (c.headB+Int.ofNat i))=decide (i=6*m))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤6*m,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalWindowFitRows boundary actualHead wall
    let R := run T c
    let n := 6*m+1
    let y := R n
    let pass := decide (2*m+advance≤q ∧ q≤4*m+advance)
    (∀ t<n,(R t).state.val<6) ∧ y.state=texOriginalWindowFitFinished pass ∧
    y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤n,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R n y pass
  let lo := 2*m+advance
  let hi := 4*m+advance
  have order : lo<hi := by dsimp [lo,hi]; omega
  have inside : hi<6*m := by dsimp [hi]; omega
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤6*m) :
      R t=⟨texOriginalWindowFitMode (texOriginalWindowFitPhase lo hi t) (decide (lo≤q∧q≤hi∧q<t)),
        c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩ := by
    induction t with
    | zero =>
      have base : texOriginalWindowFitMode (texOriginalWindowFitPhase lo hi 0) (decide (lo≤q∧q≤hi∧q<0))=0 := by
        simp [texOriginalWindowFitMode,texOriginalWindowFitPhase]
      rw [base,show c.headB+Int.ofNat 0=c.headB from Int.add_zero _]
      change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
      rw [←entry]
    | succ t ih =>
      have liveT : t<6*m := by omega
      have frame := ih (by omega)
      have phase := texOriginalFitPhaseStep lo hi t order
      have row := texOriginalWindowFitModeRow boundary actualHead wall (texOriginalWindowFitPhase lo hi t)
        (decide (lo≤q∧q≤hi∧q<t)) (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat t))
      have stopFalse : wall (c.tapeB (c.headB+Int.ofNat t))=false := by
        rw [wallChart t (by omega),decide_eq_false (Nat.ne_of_lt liveT)]
      have b := boundChart t (by omega)
      change boundary (c.tapeB (c.headB+Int.ofNat t))=decide (t=lo∨t=hi) at b
      rw [b,headChart t (by omega),stopFalse,phase.1,phase.2] at row
      dsimp only at row
      rw [texOriginalFitGoodStep] at row
      change T (texOriginalWindowFitMode (texOriginalWindowFitPhase lo hi t) (decide (lo≤q∧q≤hi∧q<t)))
        (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat t))=_ at row
      change step T (R t)=_
      rw [frame]
      unfold step
      dsimp only
      rw [row]
      dsimp only
      rw [echo,echo]
      simp only [ite_eq_right Bool.false_ne_true,Motion.delta,Int.add_zero,Int.add_assoc]
      have inc : Int.ofNat (t+1)=Int.ofNat t+1 := rfl
      rw [inc]
  have endGood : decide (lo≤q∧q≤hi∧q<6*m+1)=pass := by
    dsimp [pass]
    apply decide_eq_decide.mpr
    dsimp [lo,hi]
    omega
  have final : y=⟨texOriginalWindowFitFinished pass,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (6*m)⟩ := by
    have frame := actual (6*m) le_rfl
    have phase := texOriginalFitPhaseStep lo hi (6*m) order
    have row := texOriginalWindowFitModeRow boundary actualHead wall (texOriginalWindowFitPhase lo hi (6*m))
      (decide (lo≤q∧q≤hi∧q<6*m)) (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat (6*m)))
    have b := boundChart (6*m) le_rfl
    change boundary (c.tapeB (c.headB+Int.ofNat (6*m)))=decide (6*m=lo∨6*m=hi) at b
    have wallTrue : wall (c.tapeB (c.headB+Int.ofNat (6*m)))=true :=
      (wallChart (6*m) le_rfl).trans (decide_eq_true rfl)
    rw [b,headChart (6*m) le_rfl,wallTrue,phase.2] at row
    dsimp only at row
    rw [texOriginalFitGoodStep,endGood] at row
    change T (texOriginalWindowFitMode (texOriginalWindowFitPhase lo hi (6*m)) (decide (lo≤q∧q≤hi∧q<6*m)))
      (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat (6*m)))=_ at row
    change step T (R (6*m))=_
    rw [frame]
    unfold step
    dsimp only
    rw [row]
    dsimp only
    rw [echo,echo]
    simp only [ite_true,Motion.delta,Int.add_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [actual t (by dsimp [n] at ht; omega)]
    have bound : (texOriginalWindowFitPhase lo hi t).val<3 := (texOriginalWindowFitPhase lo hi t).isLt
    change (texOriginalWindowFitMode _ _).val<6
    unfold texOriginalWindowFitMode
    dsimp only
    split <;> omega
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro t ht
    by_cases early : t≤6*m
    · rw [actual t early]
      exact ⟨park,lease t early⟩
    · have eq : t=n := by dsimp [n] at *; omega
      rw [eq,show R n=y from rfl,final]
      exact ⟨park,lease _ le_rfl⟩

end TwoTapes.Physical.Preparation
