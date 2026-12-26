module
public import WindowTexOriginalHierarchyPhysicalDescriptionCopyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalDescriptionCopyDelimiterMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool))
    (mode : c.state=0) (endMark : c.tape (1,c.heads 1)=some false):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1-1 ∧ out.heads 2=c.heads 2-1 ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ z,out.tape (2,z)=if z=c.heads 2 then none else c.tape (2,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalDescriptionCopyTableMaterial c.state xs=
      ⟨1,fun i=>if i=2 then none else xs i,fun i=>if i=0 then .stay else .left⟩:=by
    simp [texHierarchyPhysicalDescriptionCopyTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,endMark]
  have physical : out=⟨1,fun i=>c.heads i+((if i=0 then .stay else .left):TwoTapes.StagedDecoder.Motion).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=2 then none else xs z.1 else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalDescriptionCopyTableMaterial c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool))=_
    rw [row]
  rw [physical]
  refine ⟨rfl,?_,rfl,rfl,?_,?_⟩
  · exact Int.add_zero _
  · intro i hi z;by_cases here : z=c.heads i <;> simp [here,hi,xs,texHierarchyOrdinaryScanMaterial]
  · intro z;simp

theorem texHierarchyPhysicalDescriptionCopyRewindMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool)) (mode : c.state=1)
    (marks : ∀ i<n,c.tape (1,c.heads 1-Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial) n c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1-Int.ofNat n ∧ out.heads 2=c.heads 2-Int.ofNat n ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>intro out;exact ⟨mode,rfl,(Int.sub_zero _).symm,(Int.sub_zero _).symm,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionCopyTableMaterial
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨q,h0,h1,h2,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have bit : before.tape (1,before.heads 1)=some true:=by rw [echo,h1];exact marks n (by omega)
    have row : T before.state (texHierarchyOrdinaryScanMaterial before)=
        ⟨1,texHierarchyOrdinaryScanMaterial before,fun i=>if i=0 then .stay else .left⟩:=by
      have state : before.state=1:=q
      have scan : texHierarchyOrdinaryScanMaterial before 1=some true:=bit
      simp [T,texHierarchyPhysicalDescriptionCopyTableMaterial,state,scan]
    have actual : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual,texHierarchyOrdinaryEchoMoveStepMaterial T before 1 _ row]
    refine ⟨rfl,?_,?_,?_,echo⟩
    · change before.heads 0+0=c.heads 0
      rw [Int.add_zero,h0]
    · change before.heads 1-1=c.heads 1-Int.ofNat (n+1)
      rw [h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · change before.heads 2-1=c.heads 2-Int.ofNat (n+1)
      rw [h2]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega

/-- Actual bounded copy of exactly the attained prefix length
from the retained original word. The description and ruler
heads are restored and the source remains at the true suffix
address. The whole source word is never overwritten. -/
theorem texHierarchyPhysicalDescriptionCopyMeasuredMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool)) (mode : c.state=0)
    (bits : ∀ i<n,∃ b,c.tape (0,c.heads 0+Int.ofNat i)=some b)
    (marks : ∀ i<n,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (lengthEnd : c.tape (1,c.heads 1+Int.ofNat n)=some false)
    (lengthHome : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial) (2*n+2) c
    out.state=2 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2 ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ i<n,out.tape (2,c.heads 2+Int.ofNat i)=c.tape (0,c.heads 0+Int.ofNat i)) ∧
    out.tape (2,c.heads 2+Int.ofNat n)=none ∧
    (∀ z,z<c.heads 2∨c.heads 2+Int.ofNat n<z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionCopyTableMaterial) t c).state≠2) :=by
  intro out
  let T:=texHierarchyPhysicalDescriptionCopyTableMaterial
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step n c
  obtain ⟨prior,heads,echo,copied,exterior⟩:=texHierarchyPhysicalDescriptionCopyPrefixMaterial n c mode bits marks
  have endRead : mid.tape (1,mid.heads 1)=some false:=by
    have h : mid.heads 1=c.heads 1+Int.ofNat n:=heads 1
    rw [h,echo 1 (by decide)]
    exact lengthEnd
  let start:=step mid
  obtain ⟨startMode,h0,h1,h2,startEcho,dWrite⟩:=texHierarchyPhysicalDescriptionCopyDelimiterMaterial mid prior endRead
  have start0 : start.heads 0=c.heads 0+Int.ofNat n:=h0.trans (heads 0)
  have start1 : start.heads 1=c.heads 1+Int.ofNat n-1:=h1.trans (congrArg (fun z=>z-1) (heads 1))
  have start2 : start.heads 2=c.heads 2+Int.ofNat n-1:=h2.trans (congrArg (fun z=>z-1) (heads 2))
  have source (i : Fin 3) (hi : i≠2) (z : Int) : start.tape (i,z)=c.tape (i,z):=(startEcho i hi z).trans (echo i hi z)
  have backward : ∀ i<n,start.tape (1,start.heads 1-Int.ofNat i)=some true:=by
    intro i hi
    let j:=n-1-i
    have jn : j<n:=by dsimp [j];omega
    have addr : c.heads 1+Int.ofNat n-1-Int.ofNat i=c.heads 1+Int.ofNat j:=by dsimp [j];omega
    rw [source 1 (by decide),start1,addr]
    exact marks j jn
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨q,b0,b1,b2,held⟩:=texHierarchyPhysicalDescriptionCopyRewindMaterial n start startMode backward
  have atSentinel : before.heads 1=c.heads 1-1:=by rw [b1,start1];simp only [Int.ofNat_eq_natCast];omega
  have home : before.tape (1,before.heads 1)=none:=by rw [held,atSentinel,source 1 (by decide)];exact lengthHome
  have row : T before.state (texHierarchyOrdinaryScanMaterial before)=
      ⟨2,texHierarchyOrdinaryScanMaterial before,fun i=>if i=0 then .stay else .right⟩:=by
    have state : before.state=1:=q
    have scan : texHierarchyOrdinaryScanMaterial before 1=none:=home
    simp [T,texHierarchyPhysicalDescriptionCopyTableMaterial,state,scan]
  have finish : step before=⟨2,fun i=>before.heads i+((if i=0 then .stay else .right):TwoTapes.StagedDecoder.Motion).offset,before.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T before 2 _ row
  have actual : out=step before:=by
    have clock : 2*n+2=(n+1)+(n+1):=by omega
    have cut : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    unfold out
    rw [clock,texHierarchyPrimitiveRunAppendMaterial,cut]
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [actual,finish]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change before.heads 0+0=c.heads 0+Int.ofNat n
    rw [Int.add_zero,b0,start0]
  · change before.heads 1+1=c.heads 1
    rw [atSentinel];omega
  · change before.heads 2+1=c.heads 2
    rw [b2,start2];simp only [Int.ofNat_eq_natCast];omega
  · intro i hi z;rw [held];exact source i hi z
  · intro i hi
    rw [held,dWrite,heads]
    have apart : c.heads 2+Int.ofNat i≠c.heads 2+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
    rw [ite_eq_right apart]
    exact copied i hi
  · rw [held,dWrite,heads,ite_eq_left rfl]
  · intro z hz
    rw [held,dWrite,heads]
    have apart : z≠c.heads 2+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast] at *;omega
    have outside : z<c.heads 2∨c.heads 2+Int.ofNat n≤z:=by simp only [Int.ofNat_eq_natCast] at *;omega
    rw [ite_eq_right apart]
    exact exterior z outside
  · intro t ht impossible
    by_cases left : t≤n
    · have state:=(texHierarchyPhysicalDescriptionCopyPrefixMaterial t c mode (fun i hi=>bits i (Nat.lt_of_lt_of_le hi left))
        (fun i hi=>marks i (Nat.lt_of_lt_of_le hi left))).1
      exact (by decide : (0:Fin 4)≠2) (state.symm.trans impossible)
    · let j:=t-(n+1)
      have date : t=n+1+j:=by dsimp [j];omega
      have bound : j≤n:=by dsimp [j];omega
      have cut : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
      have eq : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
        rw [date,texHierarchyPrimitiveRunAppendMaterial,cut]
      change (texHierarchyPrimitiveRunMaterial step t c).state=2 at impossible
      rw [eq] at impossible
      have state:=(texHierarchyPhysicalDescriptionCopyRewindMaterial j start startMode (fun i hi=>backward i (Nat.lt_of_lt_of_le hi bound))).1
      exact (by decide : (1:Fin 4)≠2) (state.symm.trans impossible)

end TwoTapes.Physical.Preparation
