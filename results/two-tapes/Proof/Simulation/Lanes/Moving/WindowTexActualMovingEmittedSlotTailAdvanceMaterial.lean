module
public import WindowTexActualMovingPostParentLowChartMaterial
public import WindowPhysicalReadOnlyBankAppend
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualEmittedLeaveShortHigh {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.right,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

/-- Following an actual m-cell emitted writer, A is at the real
short high, not at the next slot. Pay one physical right then a
bounded origin/low seek through the remaining part of the owned
slot; B parks at the current signed trailing position. The true
next-low bit follows from the full actual allocator/reset chart. -/
theorem texActualMovingEmittedSlotTailAdvanceMaterial {a b : Nat}
    (c : Configuration 2 a b) (entry : c.state=0)
    (A1 : Int) (slots j K m : Nat) (mp : 0<m) (kp : 0<K) (next : j+1<slots)
    (low : Fin a → Bool)
    (chart : TexActualMovingPostParentLowChartMaterial A1 slots K m low c)
    (atShortHigh : c.headA=A1+Int.ofNat (j*(K*m)+(m-1)))
    (ownsA ownsB : Int → Prop)
    (lease : ∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (park : ownsB c.headB) :
    let leave := texOriginalActualEmittedLeaveShortHigh (a:=a) (b:=b)
    let seek := taggedSeekTable .a .forward low (fun _ : Fin b=>false)
    let T := phaseSpliceTable leave seek (1:Fin 2) (0:Fin 2)
    let paid := 1+(K*m-m+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) paid (phaseSpliceNewMode 2 (1:Fin 2))
      (A1+Int.ofNat ((j+1)*(K*m))) c.headB ownsA ownsB := by
  intro leave seek T paid
  have width : 0<K*m := Nat.mul_pos kp mp
  have enough : m≤K*m := by
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt kp)
    simpa using h
  let nextA := A1+Int.ofNat ((j+1)*(K*m))
  let aStart := A1+Int.ofNat (j*(K*m)+m)
  have stepAddr : c.headA+1=aStart := by
    rw [atShortHigh]
    change A1+Int.ofNat (j*(K*m)+(m-1))+1=A1+Int.ofNat (j*(K*m)+m)
    have eq : j*(K*m)+(m-1)+1=j*(K*m)+m := by omega
    have cast : Int.ofNat (j*(K*m)+(m-1)+1)=Int.ofNat (j*(K*m)+(m-1))+1 := (Int.ofNat_add_ofNat _ 1).symm
    rw [←eq,cast]
    omega
  have echo {d : Nat} (tape : Int → Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have first : run leave c 1=⟨1,c.tapeA,c.tapeB,aStart,c.headB⟩ := by
    change step leave c=_
    unfold step
    dsimp only [leave,texOriginalActualEmittedLeaveShortHigh]
    rw [entry,ite_eq_left rfl,echo,echo]
    change (⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB+0⟩ : Configuration 2 a b)=_
    rw [stepAddr,Int.add_zero]
  have ownStart : ownsA aStart := by
    rcases em (m=K*m) with eq|ne
    · have h : aStart=nextA := by
        change A1+Int.ofNat (j*(K*m)+m)=A1+Int.ofNat ((j+1)*(K*m))
        have idx : j*(K*m)+m=(j+1)*(K*m) := by rw [Nat.succ_mul]; exact congrArg (fun v=>j*(K*m)+v) eq
        rw [idx]
      rw [h]
      simpa only [Nat.add_zero] using lease (j+1) next 0 width
    · exact lease j (by omega) m (lt_of_le_of_ne enough ne)
  have ownHigh : ownsA c.headA := by
    rw [atShortHigh]
    exact lease j (by omega) (m-1) (lt_of_lt_of_le (Nat.sub_lt mp (by decide)) enough)
  have firstPaid : ReadOnlyBankRun leave c 1 1 aStart c.headB ownsA ownsB := by
    refine ⟨?_,first,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change c.state≠1
      rw [entry]
      decide
    · intro t ht
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact ⟨ownHigh,park⟩
      · rw [first]
        exact ⟨ownStart,park⟩
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,aStart,c.headB⟩
  let d := K*m-m+1
  have coord (i : Nat) : SeekSide.a.aColumn .forward x.headA i=A1+Int.ofNat (j*(K*m)+(m+i)) := by
    change aStart+Int.ofNat i=_
    change A1+Int.ofNat (j*(K*m)+m)+Int.ofNat i=A1+Int.ofNat (j*(K*m)+(m+i))
    have cast : Int.ofNat (j*(K*m)+(m+i))=Int.ofNat (j*(K*m))+Int.ofNat (m+i) := (Int.ofNat_add_ofNat _ _).symm
    have cast2 : Int.ofNat (j*(K*m)+m)=Int.ofNat (j*(K*m))+Int.ofNat m := (Int.ofNat_add_ofNat _ _).symm
    have cast3 : Int.ofNat (m+i)=Int.ofNat m+Int.ofNat i := (Int.ofNat_add_ofNat _ _).symm
    rw [cast,cast2,cast3]
    omega
  have nextCoord : SeekSide.a.aColumn .forward x.headA (d-1)=nextA := by
    rw [coord]
    change A1+Int.ofNat (j*(K*m)+(m+(K*m-m+1-1)))=A1+Int.ofNat ((j+1)*(K*m))
    rw [Nat.succ_mul,show m+(K*m-m+1-1)=K*m by omega]
  have sees (i : Nat) (hi : i<d) :
      seekSees .a low (fun _ : Fin b=>false)
        (x.tapeA (SeekSide.a.aColumn .forward x.headA i))
        (x.tapeB (SeekSide.a.bColumn .forward x.headB i))=decide (i+1=d) := by
    change low (c.tapeA (SeekSide.a.aColumn .forward x.headA i))=_
    by_cases finish : i+1=d
    · have eq : i=d-1 := by omega
      rw [eq,nextCoord]
      have zero := chart (j+1) next 0 width
      change low (c.tapeA (A1+Int.ofNat ((j+1)*(K*m))))=_
      have trueEq : decide (i+1=d)=true := decide_eq_true_eq.mpr finish
      rw [eq] at trueEq
      rw [trueEq]
      change low (c.tapeA (A1+Int.ofNat ((j+1)*(K*m)+0)))=true at zero
      rw [Nat.add_zero] at zero
      exact zero
    · have small : m+i<K*m := by dsimp [d] at hi finish; omega
      rw [coord]
      have old := chart j (by omega) (m+i) small
      have nonzero : m+i≠0 := by omega
      simpa only [decide_eq_false nonzero,decide_eq_false finish] using old
  have grant (i : Nat) (hi : i<d) : ownsA (SeekSide.a.aColumn .forward x.headA i) := by
    by_cases finish : i+1=d
    · have eq : i=d-1 := by omega
      rw [eq,nextCoord]
      simpa only [nextA,Nat.add_zero] using lease (j+1) next 0 width
    · rw [coord]
      exact lease j (by omega) (m+i) (by dsimp [d] at hi finish; omega)
  obtain ⟨trace,early,done⟩ := runTaggedSeek .a .forward low (fun _ : Fin b=>false) x d (Nat.succ_pos _) rfl
    sees ownsA ownsB grant (fun _ _=>park)
  have atNext : run seek x d=⟨1,c.tapeA,c.tapeB,nextA,c.headB⟩ := by
    have a := (trace d le_rfl).2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),nextCoord] at a
    let z := run seek x d
    have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    change z=_
    calc
      z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := eta
      _=⟨1,c.tapeA,c.tapeB,nextA,c.headB⟩ := by
        rw [done,(trace d le_rfl).2.2.2.1,(trace d le_rfl).2.2.2.2.1,a,(trace d le_rfl).2.2.1]
        rfl
  have second : ReadOnlyBankRun seek x d 1 nextA c.headB ownsA ownsB := by
    refine ⟨fun t ht=>by rw [early t ht]; decide,atNext,?_⟩
    intro t ht
    exact ⟨(trace t ht).2.2.2.2.2.1,(trace t ht).2.2.2.2.2.2⟩
  exact readOnlyBankAppend leave seek c 1 d (1:Fin 2) (0:Fin 2) (1:Fin 2) aStart c.headB nextA c.headB
    ownsA ownsB firstPaid second (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
