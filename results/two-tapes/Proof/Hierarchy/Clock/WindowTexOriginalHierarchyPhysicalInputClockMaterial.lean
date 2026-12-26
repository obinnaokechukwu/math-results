module
public import WindowTexOriginalHierarchyPhysicalInputLengthLiftedMaterial
public import WindowTexOriginalHierarchyPhysicalWholeClockFirstMaterial
public import WindowTexOriginalHierarchyPhysicalWholeClockCostMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalWholeClockControlMaterial :=
  TexHierarchyPhysicalWholeClockLeftControlMaterial⊕(TexHierarchyPhysicalLambdaLoopControlMaterial⊕Fin 5)

def texHierarchyPhysicalInputClockGateMaterial (st : Fin 4) : Option TexHierarchyPhysicalWholeClockControlMaterial :=
  if st=2 then some (.inl (.inl (.inl (.inl (.inl 0))))) else none

def texHierarchyPhysicalInputClockTableMaterial :
    TexHierarchyOrdinaryTableMaterial 13 (Fin 4⊕TexHierarchyPhysicalWholeClockControlMaterial) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyTwoHeadLiftTableMaterial (12:Fin 13) 6 texHierarchyPhysicalInputLengthTableMaterial)
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial)
    texHierarchyPhysicalInputClockGateMaterial

/-- Complete physical clock production directly from a genuine
loaded nonempty binary input. No supplied unary n, J,V,λ,
or future clock tape. One actual length scan writes n, then
the same fixed thirteen-tape program executes the verified
least-integer clock constructor, preserving the full original
binary word and its input head. -/
theorem texHierarchyPhysicalInputClockMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 4) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (12,c.heads 12+Int.ofNat i)≠none)
    (inputEnd : c.tape (12,c.heads 12+Int.ofNat n)=none)
    (homes : ∀ j : Fin 13,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) :
    let lambda:=texHierarchyClockLambdaMaterial n
    let paid:=2*n+2+1+texHierarchyPhysicalWholeClockPaidMaterial n
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockTableMaterial) paid
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr (.inr 3)) ∧
    out.heads 11=c.heads 11+Int.ofNat (n*lambda) ∧
    (∀ i<n*lambda,out.tape (11,c.heads 11+Int.ofNat i)=some true) ∧
    out.tape (11,c.heads 11+Int.ofNat (n*lambda))=some false ∧
    out.heads 12=c.heads 12 ∧ (∀ z,out.tape (12,z)=c.tape (12,z)) ∧
    paid≤500005*(n*lambda) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr (.inr 3))) :=by
  intro lambda paid out
  let T:=texHierarchyTwoHeadLiftTableMaterial (12:Fin 13) 6 texHierarchyPhysicalInputLengthTableMaterial
  let U:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n+2) c
  have blank : c.tape (6,c.heads 6-1)≠some true:=by rw [homes];decide
  obtain ⟨done,heads,source,marks,endMark,exterior,echo,first⟩:=texHierarchyPhysicalInputLengthLiftedMaterial
    (12:Fin 13) 6 (by decide) n c mode input inputEnd blank
  have early : ∀ t<2*n+2,texHierarchyPhysicalInputClockGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalInputClockGateMaterial
    rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalInputClockGateMaterial mid.state=some (.inl (.inl (.inl (.inl (.inl 0))))):=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=1) next
  have nextHeads : next.heads=c.heads:=heads
  have inputMarks : ∀ i<n,small.tape (6,small.heads 6+Int.ofNat i)=some true:=by
    intro i hi
    have h : small.heads 6=c.heads 6:=congrFun nextHeads 6
    rw [h]
    exact marks i hi
  have inputDelimiter : small.tape (6,small.heads 6+Int.ofNat n)=some false:=by
    have h : small.heads 6=c.heads 6:=congrFun nextHeads 6
    rw [h]
    exact endMark
  have homeMarks : ∀ j : Fin 12,small.tape (j,small.heads j-1)=none:=by
    intro j
    let f:=Fin.castAdd 1 j
    have h : small.heads j=c.heads f:=congrFun nextHeads f
    rw [h]
    by_cases at6 : f=6
    · have actual : c.heads 6-1<c.heads 6:=by omega
      change next.tape (f,c.heads f-1)=none
      rw [at6]
      exact (exterior _ (Or.inl actual)).trans (homes 6)
    · exact (echo f at6 _).trans (homes f)
  have scratchN : ∀ i : Nat,small.tape (7,small.heads 7+Int.ofNat i)=none:=by
    intro i
    have h : small.heads 7=c.heads 7:=congrFun nextHeads 7
    rw [h]
    exact (echo 7 (by decide) _).trans (emptyN i)
  have scratchJ : ∀ i : Nat,small.tape (10,small.heads 10+Int.ofNat i)=none:=by
    intro i
    have h : small.heads 10=c.heads 10:=congrFun nextHeads 10
    rw [h]
    exact (echo 10 (by decide) _).trans (emptyJ i)
  obtain ⟨term,head11,clock,endClock,_heldInput,_lambdaHead,_lambdaChart⟩:=
    texHierarchyPhysicalWholeClockMaterial n positive small rfl inputMarks inputDelimiter homeMarks scratchN scratchJ
  have rightFirst:=texHierarchyPhysicalWholeClockFirstMaterial n positive small rfl inputMarks inputDelimiter homeMarks scratchN scratchJ
  let seed : TexHierarchyOrdinaryConfigurationMaterial 13 TexHierarchyPhysicalWholeClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))))
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalWholeClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small))))
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (texHierarchyPhysicalWholeClockPaidMaterial n) seed
  have localSeed : texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=1) seed=smallSeed:=rfl
  obtain ⟨projection,parked,outerEcho⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial seed (texHierarchyPhysicalWholeClockPaidMaterial n)
  rw [localSeed] at projection
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInputClockGateMaterial c (2*n+2) (texHierarchyPhysicalWholeClockPaidMaterial n)
      (.inl (.inl (.inl (.inl (.inl 0))))) early hit
  have source11 : small.heads 11=c.heads 11:=congrFun nextHeads 11
  have one : 1≤lambda:=(texHierarchyClockLambdaExactMaterial n).1
  have bound : n≤n*lambda:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n one
  have cost : texHierarchyPhysicalWholeClockPaidMaterial n≤500000*(n*lambda):=texHierarchyPhysicalWholeClockCostMaterial n positive
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr ((congrArg (fun x=>x.state) projection).trans term)
  · rw [actual];exact ((congrArg (fun x=>x.heads 11) projection).trans head11).trans (congrArg (fun h=>h+Int.ofNat (n*lambda)) source11)
  · intro i hi;rw [actual,←source11];exact (congrArg (fun x=>x.tape (11,small.heads 11+Int.ofNat i)) projection).trans (clock i hi)
  · rw [actual,←source11];exact (congrArg (fun x=>x.tape (11,small.heads 11+Int.ofNat (n*lambda))) projection).trans endClock
  · rw [actual];exact (parked 12 (by decide)).trans (congrFun nextHeads 12)
  · intro z;rw [actual];exact (outerEcho 12 (by decide) z).trans (source z)
  · dsimp [paid];omega
  · intro t ht impossible
    have noRight : ∀ j<texHierarchyPhysicalWholeClockPaidMaterial n,
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j seed).state≠.inr (.inr 3):=by
      intro j hj eq
      have proj:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalWholeClockTableMaterial seed j).1
      rw [localSeed] at proj
      exact rightFirst j hj ((congrArg (fun x=>x.state) proj).symm.trans eq)
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInputClockGateMaterial c (2*n+2)
      (texHierarchyPhysicalWholeClockPaidMaterial n) (.inl (.inl (.inl (.inl (.inl 0))))) early hit
      (fun st=>st=.inr (.inr 3)) (fun j hj=>noRight j hj) t ht) ⟨.inr (.inr 3),impossible,rfl⟩

end TwoTapes.Physical.Preparation
