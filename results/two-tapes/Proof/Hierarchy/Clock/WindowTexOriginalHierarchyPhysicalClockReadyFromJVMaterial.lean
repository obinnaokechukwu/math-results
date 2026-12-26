module
public import WindowTexOriginalHierarchyPhysicalClockSingletonDuplicateMaterial
public import WindowTexOriginalHierarchyPhysicalClockSquareReadyMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalClockSingletonDuplicateControlMaterial:=Fin 3⊕(Fin 5⊕Fin 4)

def texHierarchyPhysicalClockReadyFromJVGateMaterial (st : TexHierarchyPhysicalClockSingletonDuplicateControlMaterial):Option ((Fin 5⊕Fin 4)⊕Fin 4):=
  match st with
  | .inr (.inr q)=>if q=2 then some (.inl (.inl 0)) else none
  | _=>none

def texHierarchyPhysicalClockReadyFromJVTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalClockSingletonDuplicateControlMaterial⊕((Fin 5⊕Fin 4)⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalClockSingletonDuplicateTableMaterial
    texHierarchyPhysicalClockSquareReadyTableMaterial texHierarchyPhysicalClockReadyFromJVGateMaterial

/-- Finish physical clock operands from actual J,V templates.
The two singleton candidate tapes are authored, a real
duplicate J is produced, and that duplicate is multiplied by
the unchanged J template to author J². The retained candidate
head is physically returned. The actual first-six tapes now
satisfy the ready frame of the same measured λ selector. -/
theorem texHierarchyPhysicalClockReadyFromJVMaterial (J V : Nat) (jp : 0<J)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 3) (Option Bool)) (mode : c.state=0)
    (home0 : c.tape (0,c.heads 0-1)=none) (home1 : c.tape (1,c.heads 1-1)=none)
    (squareScratch : c.tape (2,c.heads 2-1)=none) (resultScratch : c.tape (4,c.heads 4-1)=none)
    (Jmarks : ∀ i<J,c.tape (8,c.heads 8+Int.ofNat i)=some true)
    (Jend : c.tape (8,c.heads 8+Int.ofNat J)=some false) (Jhome : c.tape (8,c.heads 8-1)=none)
    (Vchart : TexHierarchyPhysicalUnaryOperandMaterial c 3 (c.heads 3) V)
    (duplicateHome : c.tape (9,c.heads 9-1)=none) (squareHome : c.tape (5,c.heads 5-1)=none):
    let duplicatePaid:=2+1+((1*(2*J+3)+1)+1+(1*J+2))
    let squarePaid:=((J*(2*J+3)+1)+1+(J*J+2))+1+3
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockReadyFromJVTableMaterial)
      (duplicatePaid+1+squarePaid) (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let ready : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,out.heads,out.tape⟩
    let origin : Fin 6→Int:=fun i=>c.heads (Fin.castAdd 6 i)
    out.state=.inr (.inr 2) ∧ TexHierarchyPhysicalLambdaFrameMaterial J V 1 origin (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) ready) ∧
    (∀ i,i≠8 → i≠9 → out.heads i=c.heads i) ∧
    (∀ i,i≠0 → i≠1 → i≠5 → i≠9 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<duplicatePaid+1+squarePaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockReadyFromJVTableMaterial)
       t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr 2)) :=by
  intro duplicatePaid squarePaid out ready origin
  let T:=texHierarchyPhysicalClockSingletonDuplicateTableMaterial
  let U:=texHierarchyPhysicalClockSquareReadyTableMaterial
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalClockSingletonDuplicateControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) duplicatePaid seed
  obtain ⟨done,h0,h1,h8,h9,c0,e0,s0,c1,e1,s1,oldJ,dup,dupEnd,dupHome,parked,echo,first⟩:=
    texHierarchyPhysicalClockSingletonDuplicateMaterial J jp c mode home0 home1 Jmarks Jend Jhome duplicateHome
  have early : ∀ t<duplicatePaid,texHierarchyPhysicalClockReadyFromJVGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr (.inr 2):=first t ht
    change texHierarchyPhysicalClockReadyFromJVGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr q=>
        have neq : q≠2:=by intro term;exact absent (by rw [eq,term])
        simp [texHierarchyPhysicalClockReadyFromJVGateMaterial,neq]
  have hit : texHierarchyPhysicalClockReadyFromJVGateMaterial mid.state=some (.inl (.inl 0)):=by
    have state : mid.state=.inr (.inr 2):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have next8 : next.heads 8=c.heads 8:=h8
  have next5 : next.heads 5=c.heads 5:=parked 5 (by decide) (by decide) (by decide) (by decide)
  have template : ∀ i<J,next.tape (8,next.heads 8+Int.ofNat i)=some true:=by
    intro i hi
    rw [next8]
    exact (oldJ _).trans (Jmarks i hi)
  have templateEnd : next.tape (8,next.heads 8+Int.ofNat J)=some false:=by rw [next8];exact (oldJ _).trans Jend
  have templateHome : next.tape (8,next.heads 8-1)=none:=by rw [next8];exact (oldJ _).trans Jhome
  have targetHome : next.tape (5,next.heads 5-1)=none:=by rw [next5];exact (echo 5 (by decide) (by decide) (by decide) _).trans squareHome
  obtain ⟨endMode,endHead0,endHead5,J2,J2end,J2home,endParked,endEcho,endFirst⟩:=
    texHierarchyPhysicalClockSquareReadyMaterial J jp (c.heads 0) next rfl dup dupEnd template templateEnd templateHome targetHome h0 c0 s0
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) squarePaid
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockReadyFromJVGateMaterial seed duplicatePaid squarePaid
      (.inl (.inl 0)) early hit
  have heads : ∀ i,i≠8 → i≠9 → out.heads i=c.heads i:=by
    intro i not8 not9
    rw [actual]
    by_cases at0 : i=0
    · subst i;exact endHead0
    · by_cases at1 : i=1
      · subst i;exact (endParked 1 (by decide) (by decide)).trans h1
      · exact (endParked i at0 not9).trans (parked i at0 at1 not8 not9)
  have tape : ∀ i,i≠0 → i≠1 → i≠5 → i≠9 → ∀ z,out.tape (i,z)=c.tape (i,z):=by
    intro i not0 not1 not5 not9 z
    rw [actual]
    exact (endEcho i not5 z).trans (echo i not0 not1 not9 z)
  let frame:=texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) ready
  have frameHeads : frame.heads=origin:=by
    funext i
    change out.heads (Fin.castAdd 6 i)=c.heads (Fin.castAdd 6 i)
    exact heads _ (by intro eq;have h:=congrArg Fin.val eq;change i.val=8 at h;have bound:=i.isLt;omega)
      (by intro eq;have h:=congrArg Fin.val eq;change i.val=9 at h;have bound:=i.isLt;omega)
  have frame0 : TexHierarchyPhysicalUnaryOperandMaterial frame 0 (origin 0) 1:=by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have zero : i=0:=by omega
      subst i
      change out.tape (0,c.heads 0+Int.ofNat 0)=some true
      change out.tape (0,c.heads 0+0)=some true
      rw [Int.add_zero,actual]
      exact (endEcho 0 (by decide) (c.heads 0)).trans c0
    · change out.tape (0,c.heads 0+Int.ofNat 1)=some false
      rw [actual]
      exact (endEcho 0 (by decide) _).trans e0
    · change out.tape (0,c.heads 0-1)=none
      rw [actual]
      exact (endEcho 0 (by decide) _).trans s0
  have frame1 : TexHierarchyPhysicalUnaryOperandMaterial frame 1 (origin 1) 1:=by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have zero : i=0:=by omega
      subst i
      change out.tape (1,c.heads 1+Int.ofNat 0)=some true
      change out.tape (1,c.heads 1+0)=some true
      rw [Int.add_zero,actual]
      exact (endEcho 1 (by decide) (c.heads 1)).trans c1
    · change out.tape (1,c.heads 1+Int.ofNat 1)=some false
      rw [actual]
      exact (endEcho 1 (by decide) _).trans e1
    · change out.tape (1,c.heads 1-1)=none
      rw [actual]
      exact (endEcho 1 (by decide) _).trans s1
  have frame3 : TexHierarchyPhysicalUnaryOperandMaterial frame 3 (origin 3) V:=by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (tape 3 (by decide) (by decide) (by decide) (by decide) _).trans (Vchart.1 i hi)
    · exact (tape 3 (by decide) (by decide) (by decide) (by decide) _).trans Vchart.2.1
    · exact (tape 3 (by decide) (by decide) (by decide) (by decide) _).trans Vchart.2.2
  have frame5 : TexHierarchyPhysicalUnaryOperandMaterial frame 5 (origin 5) (J*J):=by
    have targetHead : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) squarePaid
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))).heads 5=c.heads 5:=
      endHead5.trans (parked 5 (by decide) (by decide) (by decide) (by decide))
    refine ⟨?_,?_,?_⟩
    · intro i hi
      change out.tape (5,c.heads 5+Int.ofNat i)=some true
      rw [actual]
      have mark:=J2 i hi
      rw [targetHead] at mark
      exact mark
    · change out.tape (5,c.heads 5+Int.ofNat (J*J))=some false
      rw [actual]
      rw [targetHead] at J2end
      exact J2end
    · change out.tape (5,c.heads 5-1)=none
      rw [actual]
      rw [targetHead] at J2home
      exact J2home
  have readyFrame : TexHierarchyPhysicalLambdaFrameMaterial J V 1 origin frame:=
    ⟨rfl,frameHeads,frame0,frame1,(tape 2 (by decide) (by decide) (by decide) (by decide) _).trans squareScratch,frame3,
      (tape 4 (by decide) (by decide) (by decide) (by decide) _).trans resultScratch,frame5⟩
  refine ⟨?_,readyFrame,heads,tape,?_⟩
  · rw [actual];exact congrArg Sum.inr endMode
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockReadyFromJVGateMaterial seed duplicatePaid squarePaid
      (.inl (.inl 0)) early hit (fun st=>st=.inr 2) (fun j hj=>endFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
