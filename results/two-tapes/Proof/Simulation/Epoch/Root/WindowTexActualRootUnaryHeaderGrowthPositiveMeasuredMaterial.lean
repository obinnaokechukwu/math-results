module
public import WindowTexActualRootUnaryHeaderGrowthLeftMaterial
public import WindowTexActualRootUnaryHeaderGrowthReturnMaterial
public import WindowTexActualRootUnaryHeaderGrowthFieldsMaterial
public import WindowTexActualRootFreshGuidePaintBackCompositionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Measured positive unary exponent increment on the actual
five-state machine. The actual old first/last charts determine
each row, produce exactly two field writes and return D0.
The mathematical exponent s is only a specification bound,
never a runtime cell count supplied to the table. -/
theorem texActualRootUnaryHeaderGrowthPositiveMeasuredMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 5 a b) (entry : c.state=0)
    (s : Nat) (positive : 0<s)
    (oldChart : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s) ∧ C.last w=decide (i=1))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1))) :
    let T:=texActualRootUnaryHeaderGrowthTableMaterial C
    let R:=run T c
    let paid:=2*s+2
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 4 ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=c.tapeA ∧
    (∀ i,0<i → i≤s+1 → let w:=out.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s+1) ∧ C.last w=decide (i=1)) ∧
    (∀ z,C.keep (out.tapeB z)=C.keep (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) :=by
  intro T R paid out
  let old:=c.headB-Int.ofNat s
  let fresh:=c.headB-Int.ofNat (s+1)
  let B1:=overwrite c.tapeB old (C.put (c.tapeB old) false (C.last (c.tapeB old)))
  let B2:=overwrite B1 fresh (C.put (B1 fresh) true false)
  obtain ⟨left,oldWritten,authored⟩:=texActualRootUnaryHeaderGrowthLeftMaterial C c entry s positive oldChart
  obtain ⟨fieldChart,kept,outside⟩:=texActualRootUnaryHeaderGrowthFieldsMaterial C c.tapeB c.headB s positive oldChart
  let d:=R (s+2)
  have dState : d.state=3:=congrArg (fun q=>q.state) authored
  have dA : d.headA=c.headA:=congrArg (fun q=>q.headA) authored
  have dB : d.headB=old:=congrArg (fun q=>q.headB) authored
  have dTapeA : d.tapeA=c.tapeA:=congrArg (fun q=>q.tapeA) authored
  have dTapeB : d.tapeB=B2:=congrArg (fun q=>q.tapeB) authored
  have address (i : Nat) (hi : i≤s) : old+Int.ofNat i=c.headB-Int.ofNat (s-i) :=by
    have cast : Int.ofNat (s-i)=Int.ofNat s-Int.ofNat i:=Int.ofNat_sub hi
    change c.headB-Int.ofNat s+Int.ofNat i=_
    rw [cast]
    omega
  have rightChart (i : Nat) (hi : i<s) : C.last (d.tapeB (d.headB+Int.ofNat i))=decide (i+1=s):=by
    rw [dB,dTapeB,address i (Nat.le_of_lt hi)]
    have f:=(fieldChart (s-i) (by omega) (by omega)).2.2
    exact f.trans (decide_eq_decide.mpr (by omega))
  obtain ⟨right,done⟩:=texActualRootUnaryHeaderGrowthReturnMaterial C d dState s positive rightChart
  have returnAt (i : Nat) (hi : i<s) : R (s+2+i)=⟨3,c.tapeA,B2,c.headA,old+Int.ofNat i⟩:=by
    have split : R (s+2+i)=run T d i:=texActualRootFreshGuideRunAddMaterial T c (s+2) i
    rw [split,right i hi,dA,dB,dTapeA,dTapeB]
  have total : paid=s+2+s:=by change 2*s+2=s+2+s; omega
  have finish : out=⟨4,c.tapeA,B2,c.headA,c.headB⟩:=by
    have split : out=run T d s:=by
      change R paid=_
      rw [total]
      exact texActualRootFreshGuideRunAddMaterial T c (s+2) s
    rw [split,done,dA,dB,dTapeA,dTapeB,address s (Nat.le_refl _),Nat.sub_self]
    change (⟨4,c.tapeA,B2,c.headA,c.headB-0⟩ : Configuration 5 a b)=_
    rw [Int.sub_zero]
  have prefixVisit (t : Nat) (ht : t<paid) :
      (R t).state≠4 ∧ ownsA (R t).headA ∧ ownsB (R t).headB :=by
    by_cases zero : t=0
    · subst t
      change c.state≠4 ∧ ownsA c.headA ∧ ownsB c.headB
      refine ⟨?_,park,?_⟩
      · rw [entry]
        decide
      · have h:=lease 0 (Nat.zero_le _)
        change ownsB (c.headB-0) at h
        simpa only [Int.sub_zero] using h
    · by_cases early : t≤s
      · let i:=t-1
        have hi : i<s:=by dsimp only [i]; omega
        have clock : 1+i=t:=by dsimp only [i]; omega
        have h : R (1+i)=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (i+1)⟩:=left i hi
        rw [clock] at h
        rw [h]
        change (1:Fin 5)≠4 ∧ ownsA c.headA ∧ ownsB (c.headB-Int.ofNat (i+1))
        exact ⟨by decide,park,lease (i+1) (by omega)⟩
      · by_cases edge : t=s+1
        · have h : R (1+s)=⟨2,c.tapeA,B1,c.headA,fresh⟩:=oldWritten
          have clock : t=1+s:=by omega
          rw [clock,h]
          change (2:Fin 5)≠4 ∧ ownsA c.headA ∧ ownsB fresh
          exact ⟨by decide,park,lease (s+1) (Nat.le_refl _)⟩
        · let i:=t-(s+2)
          have hi : i<s:=by dsimp only [i] at *; omega
          have clock : s+2+i=t:=by dsimp only [i]; omega
          have h:=returnAt i hi
          rw [clock] at h
          rw [h]
          change (3:Fin 5)≠4 ∧ ownsA c.headA ∧ ownsB (old+Int.ofNat i)
          refine ⟨by decide,park,?_⟩
          rw [address i (Nat.le_of_lt hi)]
          exact lease (s-i) (by omega)
  refine ⟨⟨fun t ht=>(prefixVisit t ht).1,congrArg (fun q=>q.state) finish,?_⟩,
    congrArg (fun q=>q.headA) finish,congrArg (fun q=>q.headB) finish,congrArg (fun q=>q.tapeA) finish,?_,?_,?_⟩
  · intro t ht
    by_cases endTime : t=paid
    · rw [endTime]
      change ownsA out.headA ∧ ownsB out.headB
      rw [finish]
      have h:=lease 0 (Nat.zero_le _)
      change ownsB (c.headB-0) at h
      exact ⟨park,by simpa only [Int.sub_zero] using h⟩
    · exact (prefixVisit t (Nat.lt_of_le_of_ne ht endTime)).2
  · intro i hi bound
    rw [finish]
    exact fieldChart i hi bound
  · intro z
    rw [finish]
    exact kept z
  · intro z no
    rw [finish]
    have ho : z≠old:=by intro eq; apply no; rw [eq]; exact writeOld
    have hf : z≠fresh:=by intro eq; apply no; rw [eq]; exact writeNew
    exact outside z ho hf

end TwoTapes.Physical.Preparation
