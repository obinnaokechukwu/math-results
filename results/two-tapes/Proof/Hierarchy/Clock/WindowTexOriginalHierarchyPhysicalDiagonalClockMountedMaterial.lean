module
public import WindowTexOriginalHierarchyPhysicalDiagonalFixedTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalDiagonalClockPaidMaterial (n : Nat):Nat :=
  (2*n+2+1+texHierarchyPhysicalWholeClockPaidMaterial n)+1+(n*texHierarchyClockLambdaMaterial n+2)

/-- Physical clock constructor mounted on the actual chosen
26-tape decider. The real nλ mark chart is at the actual
clock home, the original input remains at its own home, and
all independent interpreter work tapes have never been
touched. This uses the measured actual constructor on the
same physical finite index chart. -/
theorem texHierarchyPhysicalDiagonalClockMountedMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 4) (Option Bool)) (entry : c.state=0)
    (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)≠none)
    (inputEnd : c.tape (0,c.heads 0+Int.ofNat n)=none)
    (inputHome : c.tape (0,c.heads 0-1)=none)
    (cold : ∀ i,i≠0 → ∀ z,c.tape (i,z)=none):
    let fuel:=n*texHierarchyClockLambdaMaterial n
    let paid:=texHierarchyPhysicalDiagonalClockPaidMaterial n
    let seed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalClockControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalClockBankMaterial) paid seed
    out.state=.inr 2 ∧ out.heads 12=c.heads 12 ∧
    (∀ i≤fuel,out.tape (12,out.heads 12+Int.ofNat i)=some (decide (i<fuel))) ∧
    out.heads 0=c.heads 0 ∧ (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i,13≤i.val → out.heads i=c.heads i) ∧ (∀ i,13≤i.val → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    paid≤500009*fuel ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalClockBankMaterial) t seed).state≠.inr 2):=by
  intro fuel paid seed out
  let P:=texHierarchyPhysicalDiagonalClockPutMaterial
  let G:=texHierarchyPhysicalDiagonalClockGetMaterial
  let small:=texHierarchyPhysicalIndexedProjectMaterial P c
  have homes : ∀ j:Fin 13,small.tape (j,small.heads j-1)=none:=by
    intro j
    by_cases atInput : j=12
    · subst j;exact inputHome
    · have ne : P j≠0:=by
        intro eq
        have v:=congrArg Fin.val eq
        change (if j=12 then (0:Fin 26) else ⟨j.val+1,by omega⟩).val=0 at v
        rw [ite_eq_right atInput] at v
        change j.val+1=0 at v
        omega
      exact cold (P j) ne _
  have emptyN : ∀ i:Nat,small.tape (7,small.heads 7+Int.ofNat i)=none:=fun i=>cold 8 (by decide) _
  have emptyJ : ∀ i:Nat,small.tape (10,small.heads 10+Int.ofNat i)=none:=fun i=>cold 11 (by decide) _
  obtain ⟨done,headClock,clock,headInput,echoInput,bill,first⟩:=texHierarchyPhysicalInputClockReadyMaterial n positive small entry
    input inputEnd homes emptyN emptyJ
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 13 TexHierarchyPhysicalDiagonalClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small)
  have seedEq : texHierarchyPhysicalIndexedProjectMaterial P seed=smallSeed:=rfl
  obtain ⟨proj,park,echo⟩:=texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalDiagonalClockChartMaterial
    texHierarchyPhysicalInputClockReadyTableMaterial seed paid
  rw [seedEq] at proj
  have unused (i : Fin 26) (hi : 13≤i.val):G i=none:=by
    have ne : i≠0:=by intro eq;subst i;omega
    have large : ¬i.val≤12:=by omega
    simp [G,texHierarchyPhysicalDiagonalClockGetMaterial,ne,large]
  refine ⟨(congrArg (fun x=>x.state) proj).trans done,?_,?_,?_,?_,?_,?_,bill,?_⟩
  · exact (congrArg (fun x=>x.heads 11) proj).trans headClock
  · intro i hi
    exact (congrArg (fun x=>x.tape (11,x.heads 11+Int.ofNat i)) proj).trans (clock i hi)
  · exact (congrArg (fun x=>x.heads 12) proj).trans headInput
  · intro z;exact (congrArg (fun x=>x.tape (12,z)) proj).trans (echoInput z)
  · intro i hi;exact park i (unused i hi)
  · intro i hi z;exact echo i (unused i hi) z
  · intro t ht bad
    have old:=(texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalDiagonalClockChartMaterial
      texHierarchyPhysicalInputClockReadyTableMaterial seed t).1
    rw [seedEq] at old
    exact first t ht ((congrArg (fun x=>x.state) old).symm.trans bad)

end TwoTapes.Physical.Preparation
