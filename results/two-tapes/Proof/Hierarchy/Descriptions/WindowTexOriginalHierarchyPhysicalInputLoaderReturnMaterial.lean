module
public import WindowTexOriginalHierarchyPhysicalBlockWidthMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalInputBlockLoadMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalInputLoaderReturnControlMaterial:=Fin 3⊕(TwoTapes.StagedDecoder.Motion×Fin 3)

/-- Source-driven return from the right end of the loaded
original word. Each backwards source bit drives one actual
left width stroke of the encoded work tape. The source
is tested against its independent left blank sentinel. -/
def texHierarchyPhysicalInputLoaderReturnTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool):=
  fun st xs=>match st with
  | .inl q=>
    if q=0 then ⟨.inl 1,xs,fun i=>if i=0 then .left else .stay⟩
    else if q=1 then
      if xs 0=none then ⟨.inl 2,xs,fun i=>if i=0 then .right else .stay⟩
      else ⟨.inr (.left,0),xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩
  | .inr pair=>
    if pair=(.left,2) then ⟨.inl 1,xs,fun i=>if i=0 then .left else .stay⟩
    else
      let r:=texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2 pair xs
      ⟨.inr r.state,r.write,r.move⟩

theorem texHierarchyPhysicalInputLoaderReturnStrokePrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (t : Nat) (first : ∀ j<t,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2)) j c).state≠(.left,2)):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inr c)=
    texHierarchyOrdinaryRetagMaterial Sum.inr (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2)) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2
    let U:=texHierarchyPhysicalInputLoaderReturnTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    have live : c.state≠(.left,2):=first 0 (Nat.zero_lt_succ _)
    have one : texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial Sum.inr c)=
        texHierarchyOrdinaryRetagMaterial Sum.inr next:=by
      simp only [texHierarchyOrdinaryStepMaterial,texHierarchyOrdinaryRetagMaterial,U,
        texHierarchyPhysicalInputLoaderReturnTableMaterial,ite_eq_right live]
      rfl
    have later : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j next).state≠(.left,2):=
      fun j hj=>first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t
      (texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial Sum.inr c))=_
    rw [one]
    exact ih next later

theorem texHierarchyPhysicalInputLoaderReturnStrokeMaterial (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 1) (bit : c.tape (0,c.heads 0)≠none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=1+(2*a+2)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) paid c
    out.state=.inl 1 ∧ out.heads 0=c.heads 0-1 ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2-Int.ofNat a ∧
    out.tape=c.tape:=by
  intro paid out
  let U:=texHierarchyPhysicalInputLoaderReturnTableMaterial
  let T:=texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2
  let seed : TexHierarchyOrdinaryConfigurationMaterial 3 (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool):=⟨(.left,0),c.heads,c.tape⟩
  have row : U c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (.left,0),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    rw [entry]
    simp [U,texHierarchyPhysicalInputLoaderReturnTableMaterial,texHierarchyOrdinaryScanMaterial,bit]
  have launch : texHierarchyOrdinaryStepMaterial U c=texHierarchyOrdinaryRetagMaterial Sum.inr seed:=by
    have edge:=texHierarchyOrdinaryEchoRetagStepMaterial U c (.inr (.left,0)) row
    exact edge
  obtain ⟨done,h1,h2,park,tape,first⟩:=texHierarchyPhysicalBlockWidthMeasuredMaterial (1:Fin 3) 2 (by decide)
    .left a seed rfl width.1 width.2.1 width.2.2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*a+2) seed
  have stroke:=texHierarchyPhysicalInputLoaderReturnStrokePrefixMaterial seed (2*a+2) first
  let next:=texHierarchyOrdinaryRetagMaterial (Sum.inr : (TwoTapes.StagedDecoder.Motion×Fin 3) → TexHierarchyPhysicalInputLoaderReturnControlMaterial) mid
  have lastRow : U next.state (texHierarchyOrdinaryScanMaterial next)=
      ⟨.inl 1,texHierarchyOrdinaryScanMaterial next,fun i=>if i=0 then .left else .stay⟩:=by
    rw [show next.state=.inr (.left,2) from congrArg Sum.inr done]
    rfl
  have actual : out=⟨.inl 1,fun i=>next.heads i+((if i=0 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,next.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (1+(2*a+2)+1) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial U) (1+(2*a+2)) 1 c,
      texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial U) 1 (2*a+2) c]
    change texHierarchyOrdinaryStepMaterial U (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U)
      (2*a+2) (texHierarchyOrdinaryStepMaterial U c))=_
    rw [launch,stroke]
    exact texHierarchyOrdinaryEchoMoveStepMaterial U next _ _ lastRow
  refine ⟨congrArg (fun v=>v.state) actual,?_,?_,?_,?_⟩
  · rw [actual]
    change mid.heads 0-1=c.heads 0-1
    rw [show mid.heads 0=c.heads 0 from park 0 (by decide) (by decide)]
  · rw [actual]
    change mid.heads 1+0=c.heads 1
    rw [Int.add_zero];exact h1
  · rw [actual]
    change mid.heads 2+0=c.heads 2-Int.ofNat a
    rw [Int.add_zero]
    have edge : mid.heads 2=c.heads 2+Int.ofNat a*(-1):=h2
    rw [edge]
    omega
  · rw [actual];exact tape

/-- Actual backwards traversal of every source bit, then one
real sentinel row returning the source head to its first bit.
The whole encoded work tape and unary width are read-only. -/
theorem texHierarchyPhysicalInputLoaderReturnSweepMaterial (a n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 1)
    (bits : ∀ j<n,c.tape (0,c.heads 0-Int.ofNat j)≠none)
    (sentinel : c.tape (0,c.heads 0-Int.ofNat n)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=n*(1+(2*a+2)+1)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) paid c
    out.state=.inl 2 ∧ out.heads 0=c.heads 0-Int.ofNat n+1 ∧ out.heads 1=c.heads 1 ∧
    out.heads 2=c.heads 2-Int.ofNat (a*n) ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>
    intro paid out
    have blank : c.tape (0,c.heads 0)=none:=by simpa using sentinel
    have row : texHierarchyPhysicalInputLoaderReturnTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨.inl 2,texHierarchyOrdinaryScanMaterial c,fun i=>if i=0 then .right else .stay⟩:=by
      rw [entry]
      simp [texHierarchyPhysicalInputLoaderReturnTableMaterial,texHierarchyOrdinaryScanMaterial,blank]
    have actual : out=⟨.inl 2,fun i=>c.heads i+((if i=0 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
      have clock : paid=1:=by simp [paid]
      unfold out
      rw [clock]
      exact texHierarchyOrdinaryEchoMoveStepMaterial _ c _ _ row
    rw [actual]
    refine ⟨rfl,?_,?_,?_,rfl⟩
    · change c.heads 0+1=c.heads 0-0+1;omega
    · change c.heads 1+0=c.heads 1;omega
    · change c.heads 2+0=c.heads 2-0;omega
  | succ n ih=>
    intro paid out
    let T:=texHierarchyPhysicalInputLoaderReturnTableMaterial
    let cut:=1+(2*a+2)+1
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
    have bit : c.tape (0,c.heads 0)≠none:=by simpa using bits 0 (Nat.zero_lt_succ _)
    obtain ⟨done,h0,h1,h2,echo⟩:=texHierarchyPhysicalInputLoaderReturnStrokeMaterial a c entry bit width
    have newBits : ∀ j<n,mid.tape (0,mid.heads 0-Int.ofNat j)≠none:=by
      intro j hj;rw [h0,echo]
      have addr : c.heads 0-1-Int.ofNat j=c.heads 0-Int.ofNat (j+1):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
      rw [addr];exact bits (j+1) (Nat.succ_lt_succ hj)
    have newSentinel : mid.tape (0,mid.heads 0-Int.ofNat n)=none:=by
      rw [h0,echo]
      have addr : c.heads 0-1-Int.ofNat n=c.heads 0-Int.ofNat (n+1):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
      rw [addr];exact sentinel
    have newWidth : TexHierarchyPhysicalUnaryOperandMaterial mid 1 (mid.heads 1) a:=by
      rw [h1]
      unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
      rw [echo];exact width
    obtain ⟨term,k0,k1,k2,tape⟩:=ih mid done newBits newSentinel newWidth
    let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n*cut+1) mid
    have clock : paid=cut+(n*cut+1):=by
      dsimp [paid,cut]
      rw [Nat.succ_mul]
      omega
    have actual : out=final:=by
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c=_
      rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    rw [actual]
    refine ⟨term,?_,k1.trans h1,?_,tape.trans echo⟩
    · rw [k0,h0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [k2,h2,Nat.mul_succ]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add]
      omega

/-- Full physically measured return from the original source
right blank and encoded work end, after actual load. -/
theorem texHierarchyPhysicalInputLoaderReturnMaterial (a n : Nat) (origin work : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool))
    (entry : c.state=.inl 0) (source : c.heads 0=origin+Int.ofNat n)
    (workEnd : c.heads 2=work+Int.ofNat (a*n))
    (bits : ∀ i<n,c.tape (0,origin+Int.ofNat i)≠none) (sentinel : c.tape (0,origin-1)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=1+(n*(1+(2*a+2)+1)+1)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReturnTableMaterial) paid c
    out.state=.inl 2 ∧ out.heads 0=origin ∧ out.heads 1=c.heads 1 ∧ out.heads 2=work ∧ out.tape=c.tape:=by
  intro paid out
  let T:=texHierarchyPhysicalInputLoaderReturnTableMaterial
  let mid:=texHierarchyOrdinaryStepMaterial T c
  have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl 1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=0 then .left else .stay⟩:=by rw [entry];rfl
  have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T c _ _ row
  have actual : mid=⟨.inl 1,fun i=>c.heads i+((if i=0 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=edge
  have h0 : mid.heads 0=origin+Int.ofNat n-1:=by rw [actual];change c.heads 0-1=_;rw [source]
  have h1 : mid.heads 1=c.heads 1:=by rw [actual];change c.heads 1+0=_;omega
  have h2 : mid.heads 2=c.heads 2:=by rw [actual];change c.heads 2+0=_;omega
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
  obtain ⟨done,o0,o1,o2,held⟩:=texHierarchyPhysicalInputLoaderReturnSweepMaterial a n mid
    (congrArg (fun v=>v.state) actual) backward blank width'
  have reached : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n*(1+(2*a+2)+1)+1) mid:=by
    unfold out
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (1+(n*(1+(2*a+2)+1)+1)) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial];rfl
  rw [reached]
  exact ⟨done,by rw [o0,h0];omega,o1.trans h1,by rw [o2,h2,workEnd];omega,held.trans tape⟩

end TwoTapes.Physical.Preparation
