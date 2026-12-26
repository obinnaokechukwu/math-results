module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyOneRoundMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- n exact physical template-copy rounds, producing n*lambda
unary marks. The template is returned to the same actual left
head after every round. No counters n or lambda enter finite state;
these quantities occur only in the proof of the actual trace. -/
theorem texHierarchyPhysicalClockCopyRoundsMaterial (n lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=0) (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (template : ∀ i<lambda,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (templateEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) (n*(2*lambda+3)) c
    out.state=0 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2+Int.ofNat (n*lambda) ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (2,z)=if c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda) then some true else c.tape (2,z)) :=by
  induction n with
  | zero=>
    intro out
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [out,texHierarchyPrimitiveRunMaterial] using mode
    · simp [out,texHierarchyPrimitiveRunMaterial]
    · simp [out,texHierarchyPrimitiveRunMaterial]
    · simp [out,texHierarchyPrimitiveRunMaterial]
    · intro z
      simp [out,texHierarchyPrimitiveRunMaterial]
    · intro z
      simp [out,texHierarchyPrimitiveRunMaterial]
    · intro z
      have outside : ¬(c.heads 2≤z∧z<c.heads 2+Int.ofNat (0*lambda)):=by
        simp only [Nat.zero_mul,Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
        omega
      have outEq : out=c:=by simp [out,texHierarchyPrimitiveRunMaterial]
      rw [outEq]
      rw [ite_eq_right outside]
  | succ n ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) (n*(2*lambda+3)) c
    obtain ⟨beforeMode,h0,h1,h2,inputEcho,templateEcho,output⟩:=ih (fun i hi=>input i (by omega))
    have mark : before.tape (0,before.heads 0)=some true:=by
      rw [h0,inputEcho]
      exact input n (by omega)
    have chart : ∀ i<lambda,before.tape (1,before.heads 1+Int.ofNat i)=some true:=by
      intro i hi
      rw [h1,templateEcho]
      exact template i hi
    have right : before.tape (1,before.heads 1+Int.ofNat lambda)=some false:=by rw [h1,templateEcho];exact templateEnd
    have left : before.tape (1,before.heads 1-1)=none:=by rw [h1,templateEcho];exact templateHome
    obtain ⟨done,final0,final1,final2,finalInput,finalTemplate,finalOutput⟩:=
      texHierarchyPhysicalClockCopyOneRoundMaterial lambda before beforeMode mark chart right left
    have paid : (n+1)*(2*lambda+3)=n*(2*lambda+3)+(2*lambda+3):=by ring
    have same : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) (2*lambda+3) before:=by
      unfold out before
      rw [paid,texHierarchyPrimitiveRunAppendMaterial]
    have outputLength : (n+1)*lambda=n*lambda+lambda:=by ring
    rw [same]
    refine ⟨done,?_,final1.trans h1,?_,?_,?_,?_⟩
    · rw [final0,h0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [final2,h2,outputLength]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    · intro z
      exact (finalInput z).trans (inputEcho z)
    · intro z
      exact (finalTemplate z).trans (templateEcho z)
    · intro z
      rw [finalOutput,h2,outputLength]
      by_cases new : c.heads 2+Int.ofNat (n*lambda)≤z∧z<c.heads 2+Int.ofNat (n*lambda)+Int.ofNat lambda
      · have all : c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda+lambda):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add] at new ⊢
          omega
        rw [ite_eq_left new,ite_eq_left all]
      · rw [ite_eq_right new,output]
        have sameRange : (c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda))↔
            (c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda+lambda)):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add] at new ⊢
          omega
        by_cases inside : c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda)
        · rw [ite_eq_left inside,ite_eq_left (sameRange.mp inside)]
        · have outside : ¬(c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda+lambda)):=fun yes=>inside (sameRange.mpr yes)
          rw [ite_eq_right inside,ite_eq_right outside]

/-- The final actual paid row writes the output delimiter on tape 2
and enters the finite done state after the input length is exhausted.
Packing the prior n rounds gives the complete physical clock with
n*lambda marks and this one delimiter row. For positive lambda
the total physical time is at most 5*n*lambda+1. This is the
manuscript's repeated unary copying stage from a genuinely supplied
lambda template; constructing that template remains separate. -/
theorem texHierarchyPhysicalClockCopyWholeMaterial (n lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (lambdaPos : 0<lambda) (mode : c.state=0)
    (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (inputEnd : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (template : ∀ i<lambda,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (templateEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (1,c.heads 1-1)=none):
    let paid:=n*(2*lambda+3)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) paid c
    paid≤5*n*lambda+1 ∧ out.state=3 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧
    out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2+Int.ofNat (n*lambda) ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ i<n*lambda,out.tape (2,c.heads 2+Int.ofNat i)=some true) ∧
    out.tape (2,c.heads 2+Int.ofNat (n*lambda))=some false :=by
  intro paid out
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) (n*(2*lambda+3)) c
  obtain ⟨beforeMode,h0,h1,h2,inputEcho,templateEcho,output⟩:=
    texHierarchyPhysicalClockCopyRoundsMaterial n lambda c mode input template templateEnd templateHome
  have endRead : before.tape (0,before.heads 0)=some false:=by rw [h0,inputEcho];exact inputEnd
  let xs:=texHierarchyOrdinaryScanMaterial before
  have row : texHierarchyPhysicalUnaryClockCopyTableMaterial before.state xs=
      ⟨3,fun i=>if i=2 then some false else xs i,fun _=>.stay⟩:=by
    rw [beforeMode]
    exact texHierarchyClockCopyInputEndRowMaterial xs endRead
  have ending : texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial before=
      ⟨3,before.heads,fun z=>if z.2=before.heads z.1 then if z.1=2 then some false else xs z.1 else before.tape z⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [show texHierarchyPhysicalUnaryClockCopyTableMaterial before.state (texHierarchyOrdinaryScanMaterial before)=_ from row]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext i;exact Int.add_zero _
    · rfl
  have reached : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial before:=
    texHierarchyPrimitiveRunAppendMaterial _ (n*(2*lambda+3)) 1 c
  have count : paid≤5*n*lambda+1:=by
    have each : 2*lambda+3≤5*lambda:=by omega
    calc
      _≤n*(5*lambda)+1:=Nat.add_le_add_right (Nat.mul_le_mul_left n each) 1
      _=_:=by ring
  rw [reached,ending]
  refine ⟨count,rfl,h0,h1,h2,?_,?_,?_,?_⟩
  · intro z
    have echoed : (if z=before.heads 0 then xs 0 else before.tape (0,z))=before.tape (0,z):=by
      by_cases atHead : z=before.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
    simpa only [show ¬((0:Fin 3)=2) by decide,ite_false,echoed] using inputEcho z
  · intro z
    have echoed : (if z=before.heads 1 then xs 1 else before.tape (1,z))=before.tape (1,z):=by
      by_cases atHead : z=before.heads 1 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
    simpa only [show ¬((1:Fin 3)=2) by decide,ite_false,echoed] using templateEcho z
  · intro i hi
    have apart : c.heads 2+Int.ofNat i≠c.heads 2+Int.ofNat (n*lambda):=by
      simp only [Int.ofNat_eq_natCast];omega
    have inside : c.heads 2≤c.heads 2+Int.ofNat i∧c.heads 2+Int.ofNat i<c.heads 2+Int.ofNat (n*lambda):=by
      simp only [Int.ofNat_eq_natCast];omega
    change (if c.heads 2+Int.ofNat i=before.heads 2 then some false else before.tape (2,c.heads 2+Int.ofNat i))=some true
    rw [h2,ite_eq_right apart,output,ite_eq_left inside]
  · change (if c.heads 2+Int.ofNat (n*lambda)=before.heads 2 then some false else before.tape (2,c.heads 2+Int.ofNat (n*lambda)))=some false
    rw [h2,ite_eq_left rfl]

end TwoTapes.Physical.Preparation
