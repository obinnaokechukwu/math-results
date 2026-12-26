module
public import WindowTexOriginalHierarchyPhysicalRigClockedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The fixed p-tape unary constructor keeps its own p tapes.
Its actual output tape becomes only the clock head. The
original binary input is tape p; all thirteen work tapes
are strictly beyond it. -/
def texHierarchyPhysicalConstructibleRigPutMaterial {p : Nat} (output : Fin p) (i : Fin 15):Fin (p+14):=
  if h : i.val<12 then ⟨p+1+i.val,by omega⟩
  else if i.val=12 then ⟨p,by omega⟩
  else if i.val=13 then ⟨p+13,by omega⟩
  else Fin.castAdd 14 output

def texHierarchyPhysicalConstructibleRigGetMaterial {p : Nat} (output : Fin p) (j : Fin (p+14)):Option (Fin 15):=
  if j=Fin.castAdd 14 output then some 14
  else if j.val=p then some 12
  else if j.val=p+13 then some 13
  else if h : p<j.val ∧ j.val<p+13 then some ⟨j.val-(p+1),by omega⟩
  else none

theorem texHierarchyPhysicalConstructibleRigChartMaterial {p : Nat} (output : Fin p):
    ∀ i,texHierarchyPhysicalConstructibleRigGetMaterial output
      (texHierarchyPhysicalConstructibleRigPutMaterial output i)=some i:=by
  intro i
  have bound:=i.isLt
  have mark:=output.isLt
  by_cases low : i.val<12
  · unfold texHierarchyPhysicalConstructibleRigPutMaterial
    rw [dite_eq_left low]
    unfold texHierarchyPhysicalConstructibleRigGetMaterial
    have notClock : (⟨p+1+i.val,by omega⟩:Fin (p+14))≠Fin.castAdd 14 output:=by
      intro eq
      have v:=congrArg Fin.val eq
      change p+1+i.val=output.val at v
      omega
    rw [ite_eq_right notClock]
    have neq12 : p+1+i.val≠p:=by omega
    have neq13 : p+1+i.val≠p+13:=by omega
    have work : p<p+1+i.val∧p+1+i.val<p+13:=by omega
    change (if p+1+i.val=p then _ else if p+1+i.val=p+13 then _ else if h:p<p+1+i.val∧p+1+i.val<p+13 then _ else none)=some i
    rw [ite_eq_right neq12,ite_eq_right neq13,dite_eq_left work]
    congr 1
    apply Fin.ext
    change p+1+i.val-(p+1)=i.val
    omega
  · have tail : i.val=12∨i.val=13∨i.val=14:=by omega
    rcases tail with h|h|h
    · have eq : i=12:=Fin.ext h
      subst i
      change texHierarchyPhysicalConstructibleRigGetMaterial output (⟨p,by omega⟩:Fin (p+14))=some 12
      unfold texHierarchyPhysicalConstructibleRigGetMaterial
      have notClock : (⟨p,by omega⟩:Fin (p+14))≠Fin.castAdd 14 output:=by
        intro eq
        have v:=congrArg Fin.val eq
        change p=output.val at v
        omega
      rw [ite_eq_right notClock]
      change (if p=p then _ else _)=some 12
      rw [ite_eq_left rfl]
    · have eq : i=13:=Fin.ext h
      subst i
      change texHierarchyPhysicalConstructibleRigGetMaterial output (⟨p+13,by omega⟩:Fin (p+14))=some 13
      unfold texHierarchyPhysicalConstructibleRigGetMaterial
      have notClock : (⟨p+13,by omega⟩:Fin (p+14))≠Fin.castAdd 14 output:=by
        intro eq
        have v:=congrArg Fin.val eq
        change p+13=output.val at v
        omega
      rw [ite_eq_right notClock]
      change (if p+13=p then _ else if p+13=p+13 then _ else _)=some 13
      rw [ite_eq_right (by omega),ite_eq_left rfl]
    · have eq : i=14:=Fin.ext h
      subst i
      change texHierarchyPhysicalConstructibleRigGetMaterial output (Fin.castAdd 14 output)=some 14
      unfold texHierarchyPhysicalConstructibleRigGetMaterial
      rw [ite_eq_left rfl]

theorem texHierarchyPhysicalConstructibleRigInverseMaterial {p : Nat} (output : Fin p)
    (i : Fin (p+14)) (j : Fin 15)
    (eq : texHierarchyPhysicalConstructibleRigGetMaterial output i=some j):
    texHierarchyPhysicalConstructibleRigPutMaterial output j=i:=by
  unfold texHierarchyPhysicalConstructibleRigGetMaterial at eq
  by_cases clock : i=Fin.castAdd 14 output
  · rw [ite_eq_left clock] at eq
    have j14 : j=14:=(Option.some.inj eq).symm
    subst j
    exact clock.symm
  · rw [ite_eq_right clock] at eq
    by_cases source : i.val=p
    · rw [ite_eq_left source] at eq
      have j12 : j=12:=(Option.some.inj eq).symm
      subst j
      apply Fin.ext
      exact source.symm
    · rw [ite_eq_right source] at eq
      by_cases count : i.val=p+13
      · rw [ite_eq_left count] at eq
        have j13 : j=13:=(Option.some.inj eq).symm
        subst j
        apply Fin.ext
        exact count.symm
      · rw [ite_eq_right count] at eq
        by_cases work : p<i.val∧i.val<p+13
        · rw [dite_eq_left work] at eq
          have val : j.val=i.val-(p+1):=(congrArg Fin.val (Option.some.inj eq)).symm
          have small : j.val<12:=by omega
          unfold texHierarchyPhysicalConstructibleRigPutMaterial
          rw [dite_eq_left small]
          apply Fin.ext
          change p+1+j.val=i.val
          omega
        · rw [dite_eq_right work] at eq
          contradiction

end TwoTapes.Physical.Preparation
