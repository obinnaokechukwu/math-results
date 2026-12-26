module
public import WindowTexOriginalHierarchyPhysicalClockJVHomeMaterial
public import WindowTexOriginalHierarchyPhysicalClockReadyFromJVMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalClockJVHomeControlMaterial :=
  TexHierarchyPhysicalClockJVControlMaterial⊕(Fin 4⊕Fin 4)

abbrev TexHierarchyPhysicalClockReadyControlMaterial :=
  TexHierarchyPhysicalClockSingletonDuplicateControlMaterial⊕((Fin 5⊕Fin 4)⊕Fin 4)

def texHierarchyPhysicalClockReadyFromNGateMaterial (st : TexHierarchyPhysicalClockJVHomeControlMaterial) :
    Option TexHierarchyPhysicalClockReadyControlMaterial :=
  match st with
  | .inr (.inr q) => if q=2 then some (.inl (.inl 0)) else none
  | _ => none

def texHierarchyPhysicalClockReadyFromNTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalClockJVHomeControlMaterial⊕TexHierarchyPhysicalClockReadyControlMaterial) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalClockJVHomeTableMaterial
    texHierarchyPhysicalClockReadyFromJVTableMaterial texHierarchyPhysicalClockReadyFromNGateMaterial

def texHierarchyPhysicalClockReadyFromNPaidMaterial (n : Nat) : Nat :=
  let J:=1+n.log2
  let jvPaid:=texHierarchyPhysicalUnaryBitLengthPaidMaterial n+1+texHierarchyPhysicalUnaryBitLengthPaidMaterial J
  let homePaid:=n+2+1+(J+2)
  let duplicatePaid:=2+1+((1*(2*J+3)+1)+1+(1*J+2))
  let squarePaid:=((J*(2*J+3)+1)+1+(J*J+2))+1+3
  jvPaid+1+homePaid+1+(duplicatePaid+1+squarePaid)

/-- Construct the genuine physical λ-ready frame from the
single loaded unary input n. All control widths and selected
tracks are fixed, and the original unary n is retained at its
actual original head. The new J,V,J² and singleton marks have
been physically authored, not supplied as premises. -/
theorem texHierarchyPhysicalClockReadyFromNMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false)
    (homes : ∀ j : Fin 12,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) :
    let J:=1+n.log2
    let V:=1+J.log2
    let origin : Fin 6→Int:=fun i=>c.heads (Fin.castAdd 6 i)
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockReadyFromNTableMaterial)
      (texHierarchyPhysicalClockReadyFromNPaidMaterial n) seed
    let ready : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,out.heads,out.tape⟩
    out.state=.inr (.inr (.inr 2)) ∧
    TexHierarchyPhysicalLambdaFrameMaterial J V 1 origin (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) ready) ∧
    out.heads 6=c.heads 6 ∧ (∀ z,out.tape (6,z)=c.tape (6,z)) ∧
    out.heads 11=c.heads 11 ∧ (∀ z,out.tape (11,z)=c.tape (11,z)) ∧
    (∀ t<texHierarchyPhysicalClockReadyFromNPaidMaterial n,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockReadyFromNTableMaterial) t seed).state≠.inr (.inr (.inr 2))) :=by
  intro J V origin seed out ready
  let T:=texHierarchyPhysicalClockJVHomeTableMaterial
  let U:=texHierarchyPhysicalClockReadyFromJVTableMaterial
  let jvPaid:=texHierarchyPhysicalUnaryBitLengthPaidMaterial n+1+texHierarchyPhysicalUnaryBitLengthPaidMaterial J
  let homePaid:=n+2+1+(J+2)
  let leftPaid:=jvPaid+1+homePaid
  let duplicatePaid:=2+1+((1*(2*J+3)+1)+1+(1*J+2))
  let squarePaid:=((J*(2*J+3)+1)+1+(J*J+2))+1+3
  let rightPaid:=duplicatePaid+1+squarePaid
  let leftSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalClockJVHomeControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) leftPaid leftSeed
  obtain ⟨done,h6,_h8,_h3,tape6,Jmarks,Jend,Jhome,Vmarks,Vend,Vhome,parked,echo,first⟩:=
    texHierarchyPhysicalClockJVHomeMaterial n positive c mode input delimiter (homes 6) emptyN (homes 7) (homes 8)
      emptyJ (homes 10) (homes 3)
  have early : ∀ t<leftPaid,texHierarchyPhysicalClockReadyFromNGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state
    have absent : st≠.inr (.inr 2):=first t ht
    change texHierarchyPhysicalClockReadyFromNGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr q=>
        have neq : q≠2:=by intro same;exact absent (by rw [eq,same])
        simp [texHierarchyPhysicalClockReadyFromNGateMaterial,neq]
  have hit : texHierarchyPhysicalClockReadyFromNGateMaterial mid.state=some (.inl (.inl 0)):=by
    have state : mid.state=.inr (.inr 2):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHome (i : Fin 12) (a : i≠7) (b : i≠8) (d : i≠10) (e : i≠3) :
      next.tape (i,next.heads i-1)=none:=by
    have head : next.heads i=c.heads i:=parked i a d
    rw [head]
    exact (echo i a b d e _).trans (homes i)
  have jpos : 0<J:=by dsimp [J];omega
  have vchart : TexHierarchyPhysicalUnaryOperandMaterial next 3 (next.heads 3) V:=⟨Vmarks,Vend,Vhome⟩
  obtain ⟨rightDone,frame,headEcho,tapeEcho,rightFirst⟩:=texHierarchyPhysicalClockReadyFromJVMaterial J V jpos next rfl
    (nextHome 0 (by decide) (by decide) (by decide) (by decide))
    (nextHome 1 (by decide) (by decide) (by decide) (by decide))
    (nextHome 2 (by decide) (by decide) (by decide) (by decide))
    (nextHome 4 (by decide) (by decide) (by decide) (by decide))
    Jmarks Jend Jhome vchart
    (nextHome 9 (by decide) (by decide) (by decide) (by decide))
    (nextHome 5 (by decide) (by decide) (by decide) (by decide))
  let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) rightPaid
    (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr reached:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockReadyFromNGateMaterial leftSeed leftPaid rightPaid
      (.inl (.inl 0)) early hit
  have originEq : (fun i : Fin 6=>next.heads (Fin.castAdd 6 i))=origin:=by
    funext i
    exact parked _ (by intro eq;have h:=congrArg Fin.val eq;change i.val=7 at h;have b:=i.isLt;omega)
      (by intro eq;have h:=congrArg Fin.val eq;change i.val=10 at h;have b:=i.isLt;omega)
  have finalFrame : TexHierarchyPhysicalLambdaFrameMaterial J V 1 origin (texHierarchyPhysicalPrefixProjectMaterial (p:=6) (r:=6) ready):=by
    have rcfg : ready=(⟨0,reached.heads,reached.tape⟩:TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)):=by unfold ready;rw [actual];rfl
    rw [rcfg,←originEq]
    exact frame
  refine ⟨?_,finalFrame,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr rightDone
  · rw [actual];exact (headEcho 6 (by decide) (by decide)).trans h6
  · intro z;rw [actual];exact (tapeEcho 6 (by decide) (by decide) (by decide) (by decide) z).trans (tape6 z)
  · rw [actual];exact (headEcho 11 (by decide) (by decide)).trans (parked 11 (by decide) (by decide))
  · intro z;rw [actual];exact (tapeEcho 11 (by decide) (by decide) (by decide) (by decide) z).trans (echo 11 (by decide) (by decide) (by decide) (by decide) z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockReadyFromNGateMaterial leftSeed leftPaid rightPaid
      (.inl (.inl 0)) early hit (fun st=>st=.inr (.inr 2)) (fun j hj=>rightFirst j hj) t ht) ⟨.inr (.inr 2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
