module
public import WindowTexOriginalHierarchyPhysicalAlphabetClockPrepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual measured arbitrary-Γ clock production from the
ordinary original binary input. The same physical generator
output head has its true contiguous marks/delimiter, and the
independent original binary field and all unopened rig fields
are preserved on the same measured prefix. -/
theorem texHierarchyPhysicalAlphabetReadyMountedMaterial {p : Nat} {Q Γ : Type}
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 4) (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    (entry : c.state=0)
    (input : ∀ i<n,(c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat i)).2.2≠none)
    (delimiter : (c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat n)).2.2=none)
    (cold : ∀ i,i≠texHierarchyPhysicalAlphabetInputSourceMaterial p → ∀ z,(c.tape (i,z)).2.2=none)
    (fresh : ∀ i z,(c.tape (i,z)).2.1=false)
    (blankChart : ∀ i:Fin (p+14),i.val<p → ∀ z,(c.tape (i,z)).1=C.blank):
    let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
    let seed : TexHierarchyOrdinaryConfigurationMaterial (p+14) TexHierarchyPhysicalAlphabetPrepControlMaterial
      (TexHierarchyPhysicalClockAlphabetMaterial Γ):=texHierarchyOrdinaryRetagMaterial Sum.inl c
    ∃ paid≤4*n+8+C.constant*g n,
      let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)) paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
      out.state=.inr C.stop ∧
      (∀ i≤g n,(out.tape (Fin.castAdd 14 C.output,out.heads (Fin.castAdd 14 C.output)+Int.ofNat i)).1=
        if i<g n then C.mark else C.blank) ∧
      (∀ i z,(out.tape (i,z)).2.1=false) ∧
      out.heads source=c.heads source ∧
      (∀ z,(out.tape (source,z)).2.2=(c.tape (source,z)).2.2) ∧
      (∀ i,p<i.val → out.heads i=c.heads i) ∧
      (∀ i,p<i.val → ∀ z,(out.tape (i,z)).2.2=(c.tape (i,z)).2.2) ∧
      (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)) t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠.inr C.stop):=by
  intro source seed
  let u:=texHierarchyPhysicalAlphabetInputUnaryMaterial p
  let A:=texHierarchyPhysicalAlphabetPrepBankMaterial (p:=p) C.mark C.blank
  let B:=texHierarchyPhysicalAlphabetGenBankMaterial C.table
  let cut:=2*n+2+1+(n+1+1+(n+2))
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) cut seed
  obtain ⟨done,heads,unary,blankPrefix,echo,midFresh,bill,first⟩:=
    texHierarchyPhysicalAlphabetPrepMeasuredMaterial gp C.mark C.blank n c entry input delimiter cold fresh blankChart
  have early : ∀ t<cut,texHierarchyPhysicalAlphabetPrepGateMaterial C.entry
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state
    have absent : st≠.inr (.inr 2):=first t ht
    change texHierarchyPhysicalAlphabetPrepGateMaterial C.entry st=none
    cases eq:st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr j=>
        have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
        simp [texHierarchyPhysicalAlphabetPrepGateMaterial,neq]
  have hit : texHierarchyPhysicalAlphabetPrepGateMaterial C.entry mid.state=some C.entry:=by
    rw [show mid.state=.inr (.inr 2) from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial (p+14) Q (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
    ⟨C.entry,mid.heads,mid.tape⟩
  let get:=texHierarchyPhysicalClockGenGetMaterial (Γ:=Γ) (tapes:=p+14)
  let put:=texHierarchyPhysicalClockGenPutMaterial (Γ:=Γ) (tapes:=p+14)
  let large:=texHierarchyOrdinaryFieldProjectMaterial get next
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=p) (r:=14) large
  have inputChart : ∀ z,small.tape (⟨0,gp⟩,z)=if small.heads ⟨0,gp⟩≤z∧z<small.heads ⟨0,gp⟩+Int.ofNat n then C.mark else C.blank:=by
    intro z
    have head : small.heads ⟨0,gp⟩=c.heads u:=congrFun heads u
    rw [head]
    exact unary z
  have smallCold : ∀ i:Fin p,i≠⟨0,gp⟩ → ∀ z,small.tape (i,z)=C.blank:=by
    intro i hi z
    let j:=Fin.castAdd 14 i
    have neq : j≠u:=by
      intro eq
      have v:=congrArg Fin.val eq
      change i.val=0 at v
      exact hi (Fin.ext v)
    exact blankPrefix j i.isLt neq z
  obtain ⟨clockPaid,cost,term,marks,rightFirst⟩:=C.measured n positive small rfl inputChart smallCold
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) clockPaid next
  let paid:=cut+1+clockPaid
  let raw:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=14) C.table))
    clockPaid large
  have fullProject : texHierarchyOrdinaryFieldProjectMaterial get final=raw:=
    texHierarchyOrdinaryFieldLiftRunMaterial get put texHierarchyPhysicalClockGenLensMaterial
      (texHierarchyPhysicalPrefixLiftTableMaterial (r:=14) C.table) next clockPaid
  obtain ⟨projection,parked,_held⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=14) C.table large clockPaid
  have smallProject : texHierarchyPhysicalPrefixProjectMaterial (p:=p) (r:=14)
      (texHierarchyOrdinaryFieldProjectMaterial get final)=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) clockPaid small:=by
    rw [fullProject]
    exact projection
  have held:=texHierarchyOrdinaryFieldLiftObserverMaterial get put (fun _ x=>x.2)
    texHierarchyPhysicalClockGenOtherMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=14) C.table) next clockPaid
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C))
    paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B (texHierarchyPhysicalAlphabetPrepGateMaterial C.entry) seed cut clockPaid C.entry early hit
  have apart : source≠u:=by intro eq;have v:=congrArg Fin.val eq;change p=0 at v;omega
  refine ⟨paid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [paid];omega
  · change out.state=.inr C.stop
    rw [actual];exact congrArg Sum.inr ((congrArg (fun x=>x.state) smallProject).trans term)
  · intro i hi
    change (out.tape (Fin.castAdd 14 C.output,out.heads (Fin.castAdd 14 C.output)+Int.ofNat i)).1=
      if i<g n then C.mark else C.blank
    rw [actual]
    exact (congrArg (fun x=>x.tape (C.output,x.heads C.output+Int.ofNat i)) smallProject).trans (marks i hi)
  · intro i z
    change (out.tape (i,z)).2.1=false
    rw [actual]
    exact (congrArg Prod.fst (held i z)).trans (midFresh i z)
  · change out.heads source=c.heads source
    rw [actual]
    exact ((congrArg (fun x=>x.heads source) fullProject).trans (parked source (show p≤source.val from Nat.le_refl p))).trans (congrFun heads source)
  · intro z
    change (out.tape (source,z)).2.2=(c.tape (source,z)).2.2
    rw [actual]
    exact (congrArg Prod.snd (held source z)).trans (echo source apart z)
  · intro i hi
    change out.heads i=c.heads i
    rw [actual]
    exact ((congrArg (fun x=>x.heads i) fullProject).trans (parked i (by omega))).trans (congrFun heads i)
  · intro i hi z
    change (out.tape (i,z)).2.2=(c.tape (i,z)).2.2
    rw [actual]
    have ne : i≠u:=by intro eq;subst i;change p<0 at hi;omega
    exact (congrArg Prod.snd (held i z)).trans (echo i ne z)
  · intro t ht impossible
    have noRight : ∀ j<clockPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j next).state≠C.stop:=by
      intro j hj bad
      have field:=texHierarchyOrdinaryFieldLiftRunMaterial get put texHierarchyPhysicalClockGenLensMaterial
        (texHierarchyPhysicalPrefixLiftTableMaterial (r:=14) C.table) next j
      have pr:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=14) C.table large j).1
      have same := (congrArg (texHierarchyPhysicalPrefixProjectMaterial (p:=p) (r:=14)) field).trans pr
      exact rightFirst j hj ((congrArg (fun x=>x.state) same).symm.trans bad)
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B (texHierarchyPhysicalAlphabetPrepGateMaterial C.entry) seed cut clockPaid
      C.entry early hit (fun st=>st=C.stop) (fun j hj=>noRight j hj) t ht) ⟨C.stop,impossible,rfl⟩

end TwoTapes.Physical.Preparation
