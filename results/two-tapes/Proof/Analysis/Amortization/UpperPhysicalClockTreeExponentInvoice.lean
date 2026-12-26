module
public import UpperPhysicalClockTreeOriginalCanonicalTags
public import TwoTapes.Schedule

@[expose] public section
namespace TwoTapes.Schedule

/-- The genuine physical strong-recursion theorem can return this
exponent-indexed invoice directly: the actual begin/stop clocks,
actual failed flag, actual recursively returned children, and the
proved parent-only local clock. It avoids asking that physical
induction to know the abstract normalized certificate's chosen H
in advance. The canonical width/arity are literal in the tree. -/
inductive ClockTree.TexExponentInvoice (C : Nat) : Nat→ClockTree→Prop
  | unit (u v : Nat) (localClock : v-u≤C) :
      TexExponentInvoice C 0 (.leaf u v)
  | positive (s u v : Nat) (failed : Bool) (kids : Fin (arity s)→ClockTree)
      (sPos : 0<s)
      (localClock : v-u≤clockSum (fun j=>if hj : j<arity s then (kids ⟨j,hj⟩).elapsed else 0) (arity s)+
        C*(2^s+if failed then arity s*2^s else 0))
      (recur : ∀ j,TexExponentInvoice C (s-decrement s) (kids j)) :
      TexExponentInvoice C s (.fork u v (2^s) (arity s) failed kids)

/-- The physical exponent-indexed tree fits the exact level-specific
normalized schedule, with its uniquely determined terminal depth.
The same actual tree supplies both the previous elapsed-time fold
and the canonical node/tag census. No separate tree or assumed
height agreement is introduced. -/
theorem ClockTree.TexExponentInvoice.toScheduledFitAt
    {C e : Nat} {t : ClockTree} (actual : ClockTree.TexExponentInvoice C e t) :
    ∀ (H level : Nat) (s : Nat→Nat),
      level≤H → s level=e → s H=0 →
      (∀ l<H,0<s l ∧ s (l+1)+decrement (s l)=s l) →
      ClockTree.Fits C t (2^(s level)) (H-level) ∧
      ClockTree.TexCanonicalShape H (fun l=>2^(s l)) (fun l=>arity (s l)) level t := by
  induction actual with
  | unit u v localClock =>
    intro H level s leH same terminal schedule
    have atEnd : level=H := by
      by_cases early : level<H
      · have live := (schedule level early).1
        omega
      · omega
    subst H
    refine ⟨?_,ClockTree.TexCanonicalShape.leaf level u v rfl⟩
    rw [same,Nat.pow_zero,Nat.sub_self]
    exact ClockTree.Fits.leaf u v localClock
  | positive exponent u v failed kids exponentPos localClock recur ih =>
    intro H level s leH same terminal schedule
    have early : level<H := by
      by_cases atEnd : level=H
      · rw [atEnd,terminal] at same
        omega
      · omega
    have next : s (level+1)=exponent-decrement exponent := by
      have h := (schedule level early).2
      rw [same] at h
      omega
    have child : ∀ j : Fin (arity exponent),
        ClockTree.Fits C (kids j) (2^(exponent-decrement exponent)) (H-(level+1)) ∧
        ClockTree.TexCanonicalShape H (fun l=>2^(s l)) (fun l=>arity (s l)) (level+1) (kids j) := by
      intro j
      have h := ih j H (level+1) s (by omega) next terminal schedule
      rw [next] at h
      exact h
    have width : (2:Nat)^exponent=arity exponent*2^(exponent-decrement exponent) := by
      unfold arity
      have de : decrement exponent≤exponent := by unfold decrement; exact Nat.min_le_left _ _
      have split : decrement exponent+(exponent-decrement exponent)=exponent := by omega
      rw [←Nat.pow_add,split]
    refine ⟨?_,?_⟩
    · rw [same,show H-level=H-(level+1)+1 by omega]
      exact ClockTree.Fits.fork u v (2^exponent) (arity exponent) (2^(exponent-decrement exponent))
        (H-(level+1)) failed kids width localClock (fun j=>(child j).1)
    · exact ClockTree.TexCanonicalShape.fork level u v (2^exponent) (arity exponent) failed kids early
        (by rw [same]) (by rw [same]) (fun j=>(child j).2)

/-- Whole epoch specialization at level zero: the normalized
canonical certificate supplies the exact exponent chain and its
terminal level, while the original physical recursive tree supplies
only its genuine exponent invoice. -/
theorem ClockTree.TexExponentInvoice.toWholeEpochScheduledFit
    {C e : Nat} {t : ClockTree} (actual : ClockTree.TexExponentInvoice C e t)
    (H : Nat) (s : Nat→Nat) (initial : s 0=e) (terminal : s H=0)
    (schedule : ∀ l<H,0<s l ∧ s (l+1)+decrement (s l)=s l) :
    ClockTree.Fits C t (2^e) H ∧
      ClockTree.TexCanonicalShape H (fun l=>2^(s l)) (fun l=>arity (s l)) 0 t := by
  have h := actual.toScheduledFitAt H 0 s (Nat.zero_le _) initial terminal schedule
  rw [initial,Nat.sub_zero] at h
  exact h

end TwoTapes.Schedule
