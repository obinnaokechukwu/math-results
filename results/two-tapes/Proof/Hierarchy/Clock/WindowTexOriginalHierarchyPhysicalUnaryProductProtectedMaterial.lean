module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyWholeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The unary product's actual output writer touches only its
fresh interval including the final delimiter. In particular its
independent left blank sentinel survives for a physical rewind. -/
theorem texHierarchyPhysicalUnaryProductExteriorMaterial (n lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (inputEnd : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (template : ∀ i<lambda,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (templateEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial)
      (n*(2*lambda+3)+1) c
    ∀ z,z<c.heads 2∨c.heads 2+Int.ofNat (n*lambda)<z → out.tape (2,z)=c.tape (2,z) :=by
  intro out
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial)
    (n*(2*lambda+3)) c
  obtain ⟨beforeMode,h0,_h1,h2,inputEcho,_templateEcho,output⟩:=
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
  intro z exterior
  rw [reached,ending]
  change (if z=before.heads 2 then some false else before.tape (2,z))=c.tape (2,z)
  rw [h2]
  have nonnegative : 0≤Int.ofNat (n*lambda):=Int.natCast_nonneg _
  have apart : z≠c.heads 2+Int.ofNat (n*lambda):=by rcases exterior with h|h <;> omega
  have outside : ¬(c.heads 2≤z∧z<c.heads 2+Int.ofNat (n*lambda)):=by rcases exterior with h|h <;> omega
  rw [ite_eq_right apart,output,ite_eq_right outside]

/-- The physical unary product terminal is absorbing, hence
cannot occur before an actual measured live prefix. -/
theorem texHierarchyPhysicalUnaryProductDoneAbsorbsMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (done : c.state=3) (t : Nat):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) t c).state=3 :=by
  induction t generalizing c with
  | zero=>exact done
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial c
    have held : next.state=3:=by
      change (texHierarchyPhysicalUnaryClockCopyTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)).state=3
      rw [done]
      rfl
    exact ih next held

theorem texHierarchyPhysicalUnaryProductFirstMaterial (n lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (template : ∀ i<lambda,c.tape (1,c.heads 1+Int.ofNat i)=some true)
    (templateEnd : c.tape (1,c.heads 1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (1,c.heads 1-1)=none)
    (t : Nat) (before : t<n*(2*lambda+3)+1):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) t c).state≠3 :=by
  intro impossible
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial
  let reached:=texHierarchyPrimitiveRunMaterial step t c
  let rest:=n*(2*lambda+3)-t
  have sum : n*(2*lambda+3)=t+rest:=by dsimp [rest];omega
  have later:=texHierarchyPhysicalUnaryProductDoneAbsorbsMaterial reached impossible rest
  have same : texHierarchyPrimitiveRunMaterial step (n*(2*lambda+3)) c=
      texHierarchyPrimitiveRunMaterial step rest reached:=by rw [sum,texHierarchyPrimitiveRunAppendMaterial]
  have live:=(texHierarchyPhysicalClockCopyRoundsMaterial n lambda c mode input template templateEnd templateHome).1
  have never : (texHierarchyPrimitiveRunMaterial step (n*(2*lambda+3)) c).state=3:=
    (congrArg (fun x=>x.state) same).trans later
  exact (by decide : (0:Fin 5)≠3) (live.symm.trans never)

end TwoTapes.Physical.Preparation
