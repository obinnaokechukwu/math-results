module
public import WindowTexOriginalHierarchyPhysicalInputLoaderReturnMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalInputLoaderReturnStrokeFirstMaterial (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 1) (bit : c.tape (0,c.heads 0)≠none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t≤1+(2*a+2)+1,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) t c).state≠.inl 2:=by
  let U:=texHierarchyPhysicalInputLoaderReturnTableMaterial
  let T:=texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2
  let seed : TexHierarchyOrdinaryConfigurationMaterial 3 (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool):=⟨(.left,0),c.heads,c.tape⟩
  have row : U c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (.left,0),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    rw [entry]
    simp [U,texHierarchyPhysicalInputLoaderReturnTableMaterial,texHierarchyOrdinaryScanMaterial,bit]
  have launch : texHierarchyOrdinaryStepMaterial U c=texHierarchyOrdinaryRetagMaterial Sum.inr seed:=
    texHierarchyOrdinaryEchoRetagStepMaterial U c (.inr (.left,0)) row
  have widthFirst:=(texHierarchyPhysicalBlockWidthMeasuredMaterial (1:Fin 3) 2 (by decide)
    .left a seed rfl width.1 width.2.1 width.2.2).2.2.2.2.2
  intro t ht bad
  cases t with
  | zero=>
    have neq : (1:Fin 3)≠2:=by decide
    exact neq (Sum.inl.inj (entry.symm.trans bad))
  | succ t=>
    by_cases early : t≤2*a+2
    · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t (texHierarchyOrdinaryStepMaterial U c)).state=.inl 2 at bad
      rw [launch,texHierarchyPhysicalInputLoaderReturnStrokePrefixMaterial seed t
        (fun i hi=>widthFirst i (Nat.lt_of_lt_of_le hi early))] at bad
      exact Sum.inr_ne_inl bad
    · have eq : t+1=1+(2*a+2)+1:=by omega
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (t+1) c).state=.inl 2 at bad
      rw [eq] at bad
      have done:=(texHierarchyPhysicalInputLoaderReturnStrokeMaterial a c entry bit width).1
      exact (by decide : (1:Fin 3)≠2) (Sum.inl.inj (done.symm.trans bad))

theorem texHierarchyPhysicalInputLoaderReturnSweepFirstMaterial (a n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 1)
    (bits : ∀ j<n,c.tape (0,c.heads 0-Int.ofNat j)≠none)
    (sentinel : c.tape (0,c.heads 0-Int.ofNat n)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t<n*(1+(2*a+2)+1)+1,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) t c).state≠.inl 2:=by
  induction n generalizing c with
  | zero=>
    intro t ht bad
    have eq : t=0:=by simp at ht;omega
    subst t
    exact (by decide : (1:Fin 3)≠2) (Sum.inl.inj (entry.symm.trans bad))
  | succ n ih=>
    intro t ht bad
    let T:=texHierarchyPhysicalInputLoaderReturnTableMaterial
    let cut:=1+(2*a+2)+1
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
    have bit : c.tape (0,c.heads 0)≠none:=by simpa using bits 0 (Nat.zero_lt_succ _)
    obtain ⟨done,h0,h1,_h2,echo⟩:=texHierarchyPhysicalInputLoaderReturnStrokeMaterial a c entry bit width
    by_cases before : t≤cut
    · exact texHierarchyPhysicalInputLoaderReturnStrokeFirstMaterial a c entry bit width t before bad
    · have bits' : ∀ j<n,mid.tape (0,mid.heads 0-Int.ofNat j)≠none:=by
        intro j hj
        rw [h0,echo]
        have addr : c.heads 0-1-Int.ofNat j=c.heads 0-Int.ofNat (j+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
        rw [addr];exact bits (j+1) (Nat.succ_lt_succ hj)
      have blank : mid.tape (0,mid.heads 0-Int.ofNat n)=none:=by
        rw [h0,echo]
        have addr : c.heads 0-1-Int.ofNat n=c.heads 0-Int.ofNat (n+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
        rw [addr];exact sentinel
      have width' : TexHierarchyPhysicalUnaryOperandMaterial mid 1 (mid.heads 1) a:=by
        rw [h1]
        unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
        rw [echo];exact width
      let j:=t-cut
      have date : t=cut+j:=by dsimp [j];omega
      have short : j<n*cut+1:=by
        rw [Nat.succ_mul] at ht
        change t<n*cut+cut+1 at ht
        dsimp [j];omega
      have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j mid:=by rw [date,texHierarchyPrimitiveRunAppendMaterial]
      rw [same] at bad
      exact ih mid done bits' blank width' j short bad

/-- Actual returned original input and encoded work homes are
hit only by the final physical left-sentinel producing row. -/
theorem texHierarchyPhysicalInputLoaderReturnFirstMaterial (a n : Nat) (origin : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 0) (source : c.heads 0=origin+Int.ofNat n)
    (bits : ∀ i<n,c.tape (0,origin+Int.ofNat i)≠none) (sentinel : c.tape (0,origin-1)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t<1+(n*(1+(2*a+2)+1)+1),(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) t c).state≠.inl 2:=by
  let T:=texHierarchyPhysicalInputLoaderReturnTableMaterial
  let mid:=texHierarchyOrdinaryStepMaterial T c
  have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl 1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=0 then .left else .stay⟩:=by rw [entry];rfl
  have actual : mid=⟨.inl 1,fun i=>c.heads i+((if i=0 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T c _ _ row
  have h0 : mid.heads 0=origin+Int.ofNat n-1:=by rw [actual];change c.heads 0-1=_;rw [source]
  have h1 : mid.heads 1=c.heads 1:=by rw [actual];change c.heads 1+0=_;omega
  have tape : mid.tape=c.tape:=congrArg (fun v=>v.tape) actual
  have backward : ∀ j<n,mid.tape (0,mid.heads 0-Int.ofNat j)≠none:=by
    intro j hj
    let i:=n-1-j
    have small : i<n:=by dsimp [i];omega
    have addr : origin+Int.ofNat n-1-Int.ofNat j=origin+Int.ofNat i:=by dsimp [i];omega
    rw [h0,tape,addr];exact bits i small
  have blank : mid.tape (0,mid.heads 0-Int.ofNat n)=none:=by
    rw [h0,tape,show origin+Int.ofNat n-1-Int.ofNat n=origin-1 from by omega]
    exact sentinel
  have width' : TexHierarchyPhysicalUnaryOperandMaterial mid 1 (mid.heads 1) a:=by
    rw [h1]
    unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
    rw [tape];exact width
  intro t ht bad
  cases t with
  | zero=>exact (by decide : (0:Fin 3)≠2) (Sum.inl.inj (entry.symm.trans bad))
  | succ t=>
    have short : t<n*(1+(2*a+2)+1)+1:=by omega
    exact texHierarchyPhysicalInputLoaderReturnSweepFirstMaterial a n mid
      (congrArg (fun v=>v.state) actual) backward blank width' t short bad

end TwoTapes.Physical.Preparation
