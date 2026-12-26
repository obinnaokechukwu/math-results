module
public import WindowTexOriginalHierarchyPhysicalConventionalClockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual paid witness at each member of a finite initial
range gives one common finite bound. No probability or
asymptotic witness is required for the finite exceptions. -/
theorem texHierarchyFiniteInitialPaidBoundMaterial (P : Nat→Nat→Prop)
    (total : ∀ n,0<n → ∃ paid,P n paid) (N : Nat):
    ∃ A : Nat,∀ n,0<n → n<N → ∃ paid≤A,P n paid:=by
  induction N with
  | zero=>exact ⟨0,fun _ _ impossible=>False.elim (Nat.not_lt_zero _ impossible)⟩
  | succ N ih=>
    obtain ⟨A,old⟩:=ih
    by_cases positive : 0<N
    · obtain ⟨extra,actual⟩:=total N positive
      refine ⟨A+extra,?_⟩
      intro n np small
      by_cases previous : n<N
      · obtain ⟨paid,bound,spec⟩:=old n np previous
        exact ⟨paid,by omega,spec⟩
      · have eq : n=N:=by omega
        subst n
        exact ⟨extra,by omega,actual⟩
    · refine ⟨A,?_⟩
      intro n np small
      exfalso
      omega

theorem texHierarchyEventualPaidUniformMaterial (g : Nat→Nat) (P : Nat→Nat→Prop)
    (atLeast : ∀ n,n≤g n)
    (total : ∀ n,0<n → ∃ paid,P n paid)
    (eventual : ∃ K N : Nat,∀ n,0<n → N≤n → ∃ paid≤K*g n,P n paid):
    ∃ C : Nat,∀ n,0<n → ∃ paid≤C*g n,P n paid:=by
  obtain ⟨K,N,large⟩:=eventual
  obtain ⟨A,small⟩:=texHierarchyFiniteInitialPaidBoundMaterial P total N
  refine ⟨K+A,?_⟩
  intro n np
  by_cases high : N≤n
  · obtain ⟨paid,bound,actual⟩:=large n np high
    exact ⟨paid,Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),actual⟩
  · obtain ⟨paid,bound,actual⟩:=small n np (by omega)
    have one : 1≤g n:=Nat.le_trans np (atLeast n)
    have absorbed : A≤A*g n:=by
      have h:=Nat.mul_le_mul_left A one
      simpa only [Nat.mul_one] using h
    have more : A*g n≤(K+A)*g n:=Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact ⟨paid,Nat.le_trans bound (Nat.le_trans absorbed more),actual⟩

def TexHierarchyPhysicalConventionalClockPaidMaterial {p : Nat} {Q Γ : Type}
    (gp : 0<p) (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (entry stop : Q)
    (output : Fin p) (mark blank : Γ) (g : Nat→Nat) (n paid : Nat):Prop:=
  let seed:=texHierarchyPhysicalZeroUnaryMaterial gp entry mark blank n
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed
  out.state=stop ∧
  (∀ i≤g n,out.tape (output,Int.ofNat i)=if i<g n then mark else blank) ∧
  (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state≠stop)

/-- Exactly the usual total conventional generator with
an eventual O(g(n)) bound, before absorbing the finite
initial exceptions. -/
structure TexHierarchyPhysicalEventualConventionalClockMaterial (p : Nat) (Q Γ : Type)
    (g : Nat → Nat) (gp : 0<p) where
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  stop : Q
  output : Fin p
  mark : Γ
  blank : Γ
  apart : mark≠blank
  total : ∀ n,0<n → ∃ paid,TexHierarchyPhysicalConventionalClockPaidMaterial gp table entry stop output mark blank g n paid
  eventual : ∃ K N : Nat,∀ n,0<n → N≤n → ∃ paid≤K*g n,
    TexHierarchyPhysicalConventionalClockPaidMaterial gp table entry stop output mark blank g n paid

/-- No physical machine changes: only the constant is
enlarged using its actual finite initial paid witnesses. -/
noncomputable def texHierarchyPhysicalEventualConventionalUniformMaterial {p : Nat} {Q Γ : Type}
    (g : Nat→Nat) (gp : 0<p) (C : TexHierarchyPhysicalEventualConventionalClockMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):TexHierarchyPhysicalConventionalClockConstructorMaterial p Q Γ g gp:=
  let h:=texHierarchyEventualPaidUniformMaterial g
    (TexHierarchyPhysicalConventionalClockPaidMaterial gp C.table C.entry C.stop C.output C.mark C.blank g)
    atLeast C.total C.eventual
  ⟨C.table,C.entry,C.stop,C.output,C.mark,C.blank,C.apart,Classical.choose h,Classical.choose_spec h⟩

end TwoTapes.Physical.Preparation
