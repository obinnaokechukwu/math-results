module
public import WindowTexOriginalHierarchyPhysicalThreeKeyFirstMaterial
public import WindowTexOriginalHierarchyPhysicalPayloadSkipFirstMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalLabeledSearchRowControlMaterial:=TexHierarchyPhysicalThreeKeyControlMaterial⊕Fin 7

/-- Only a genuinely completed mismatching three-key comparison
enters the physical five-field payload skip. A completed match
does not enter that bank: its attained head is precisely the
first payload field. -/
def texHierarchyPhysicalLabeledSearchRowGateMaterial (st : TexHierarchyPhysicalThreeKeyControlMaterial):Option (Fin 7):=
  match st with
  | .inr (.inr (prior,.inr (last,q)))=>if q=2 ∧ (prior&&last)=false then some 0 else none
  | _=>none

def texHierarchyPhysicalLabeledSearchRowTableMaterial :
    TexHierarchyOrdinaryTableMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalThreeKeyTableMaterial 0 1 2 3)
    (texHierarchyPhysicalPayloadSkipTableMaterial 0) texHierarchyPhysicalLabeledSearchRowGateMaterial

def texHierarchyPhysicalLabeledKeyPaidMaterial (n0 m0 n1 m1 n2 m2 : Nat):Nat :=
  let p0:=(max n0 m0+1)+1+(m0+2)
  let p1:=(max n1 m1+1)+1+(m1+2)
  let p2:=(max n2 m2+1)+1+(m2+2)
  p0+1+(p1+1+p2)

/-- One actual labeled row comparison under the same static
search-row table. It ends at the actual beginning of that row's
payload, with the original key scratch tapes restored and the
finite conjunction bits physically stored. No payload is read
on this prefix, even on the mismatching route. -/
theorem texHierarchyPhysicalLabeledSearchRowCompareMaterial
    (n0 m0 n1 m1 n2 m2 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (labels : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) [n0,n1,n2])
    (key0 : ∀ j<m0,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat m0)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<m1,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat m1)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<m2,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat m2)=some false) (home2 : c.tape (3,c.heads 3-1)=none):
    let T:=texHierarchyPhysicalThreeKeyTableMaterial (0:Fin 4) 1 2 3
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl c
    let paid:=texHierarchyPhysicalLabeledKeyPaidMaterial n0 m0 n1 m1 n2 m2
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) paid
      (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    let matchBit:=decide (n0=m0)&&decide (n1=m1)&&decide (n2=m2)
    out=texHierarchyOrdinaryRetagMaterial Sum.inl mid ∧
    mid.state=.inr (.inr (decide (n0=m0)&&decide (n1=m1),.inr (decide (n2=m2),2))) ∧
    mid.heads 0=c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1 ∧
    (∀ i,i≠0 → mid.heads i=c.heads i) ∧ mid.tape=c.tape ∧
    (∀ t<paid,texHierarchyPhysicalLabeledSearchRowGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none) ∧
      texHierarchyPhysicalLabeledSearchRowGateMaterial mid.state=(if matchBit then none else some 0) :=by
  intro T seed paid mid out matchBit
  let U:=texHierarchyPhysicalPayloadSkipTableMaterial (0:Fin 4)
  change (∀ j<n0,c.tape (0,c.heads 0+Int.ofNat j)=some true) ∧ c.tape (0,c.heads 0+Int.ofNat n0)=some false ∧
    (∀ j<n1,c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat j)=some true) ∧
    c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1)=some false ∧
    (∀ j<n2,c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat j)=some true) ∧
    c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2)=some false ∧ True at labels
  obtain ⟨l0,e0,l1,e1,l2,e2,_⟩:=labels
  obtain ⟨done,head,parked,echo,first⟩:=texHierarchyPhysicalThreeKeyFirstMaterial (0:Fin 4) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    n0 m0 n1 m1 n2 m2 c mode l0 e0 key0 end0 home0 l1 e1 key1 end1 home1 l2 e2 key2 end2 home2
  have early : ∀ t<paid,texHierarchyPhysicalLabeledSearchRowGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have exclude : ∀ b d,st≠.inr (.inr (b,.inr (d,2))):=first t ht
    change texHierarchyPhysicalLabeledSearchRowGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr middle=>
      cases middle with
      | inl _=>rfl
      | inr pair=>
        rcases pair with ⟨b,q⟩
        cases q with
        | inl _=>rfl
        | inr pair=>
          rcases pair with ⟨d,j⟩
          have notDone : j≠2:=by
            intro terminal
            exact exclude b d (by rw [eq,terminal])
          simp [texHierarchyPhysicalLabeledSearchRowGateMaterial,notDone]
  have same : out=texHierarchyOrdinaryRetagMaterial Sum.inl mid:=
    texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial seed paid early
  refine ⟨same,done,head,parked,echo,early,?_⟩
  have exactDone : mid.state=.inr (.inr (decide (n0=m0)&&decide (n1=m1),.inr (decide (n2=m2),2))):=done
  rw [exactDone]
  cases p : decide (n0=m0)&&decide (n1=m1) <;> cases q : decide (n2=m2) <;>
    simp [texHierarchyPhysicalLabeledSearchRowGateMaterial,matchBit,p,q]

end TwoTapes.Physical.Preparation
