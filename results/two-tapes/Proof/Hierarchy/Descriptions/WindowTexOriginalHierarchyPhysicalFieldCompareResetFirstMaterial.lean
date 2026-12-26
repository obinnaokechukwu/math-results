module
public import WindowTexOriginalHierarchyPhysicalFieldRewindMeasuredMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalFieldCompareResetMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- On every strict prefix of the paid n+2 scratch rewind, the
bank is on its initial delimiter row or its live rewind row.
Only the actual independent blank-sentinel bounce first enters
mode 2, allowing a genuine phase change on the next paid row. -/
theorem texHierarchyPhysicalFieldRewindFirstMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool))
    (b : Bool) (mode : c.state=(b,0))
    (tableEnd : c.tape (0,c.heads 0)=some false)
    (keyEnd : c.tape (1,c.heads 1)=some false)
    (marks : ∀ i<n,c.tape (1,c.heads 1-1-Int.ofNat i)=some true)
    (t : Nat) (within : t<n+2):
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial) t c
    reached.state=(b,0)∨reached.state=(b,1) :=by
  cases t with
  | zero=>exact Or.inl mode
  | succ t=>
    let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldRewindTableMaterial
    let start:=step c
    have launch:=texHierarchyPhysicalFieldRewindLaunchMaterial c b mode tableEnd keyEnd
    have mode1 : start.state=(b,1):=congrArg TexHierarchyOrdinaryConfigurationMaterial.state launch
    have head1 : start.heads 1=c.heads 1-1:=by
      have head : start.heads 1=c.heads 1+(-1):=congrArg (fun x=>x.heads 1) launch
      rw [head]
      omega
    have echo : start.tape=c.tape:=by rw [show start=⟨(b,1),fun i=>c.heads i+((if i=0 then .right else .left):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩ from launch]
    have firstMarks : ∀ i<t,start.tape (1,start.heads 1-Int.ofNat i)=some true:=by
      intro i hi
      rw [echo,head1]
      exact marks i (by omega)
    have current:=texHierarchyPhysicalFieldRewindMarksMaterial t start b mode1 firstMarks
    exact Or.inr current.1

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The combined field bank has no rewind-complete terminal on
any strict earlier paid prefix. Equality/inequality in the
comparator itself is not a whole-field completion. -/
theorem texHierarchyPhysicalFieldCompareResetFirstMaterial (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (left : TexHierarchyUnaryCompareChartMaterial c 0 n)
    (right : TexHierarchyUnaryCompareChartMaterial c 1 m)
    (t : Nat) (within : t<(max n m+1)+1+(m+2)):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    ∀ b,out.state≠.inr (b,2) :=by
  intro out b
  let T:=texHierarchyPhysicalUnaryCompareTableMaterial
  let U:=texHierarchyPhysicalFieldRewindTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (max n m+1) c
  have first : ∀ j<max n m+1,texHierarchyPhysicalFieldCompareGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none:=by
    intro j hj
    have live:=texHierarchyPhysicalUnaryCompareFirstMaterial n m c (Or.inl mode) left right j (by omega)
    rcases live with eq|eq
    · simp [T,texHierarchyPhysicalFieldCompareGateMaterial,eq]
    · simp [T,texHierarchyPhysicalFieldCompareGateMaterial,eq]
  by_cases before : t≤max n m+1
  · have measured : out=texHierarchyOrdinaryRetagMaterial Sum.inl
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c):=
      texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalFieldCompareGateMaterial c t
        (fun j hj=>first j (by omega))
    rw [measured]
    exact Sum.inl_ne_inr
  · obtain ⟨verdict,h0,h1,echo⟩:=texHierarchyPhysicalUnaryCompareMeasuredMaterial n m c (Or.inl mode) left right
    have hit : texHierarchyPhysicalFieldCompareGateMaterial mid.state=some (decide (n=m),0):=by
      change mid.state=(if c.state=0 ∧ n=m then 2 else 3) at verdict
      rw [verdict]
      by_cases equal : n=m <;> simp [texHierarchyPhysicalFieldCompareGateMaterial,mode,equal]
    let next : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool):=
      ⟨(decide (n=m),0),mid.heads,mid.tape⟩
    have next0 : next.heads 0=c.heads 0+Int.ofNat n:=h0
    have next1 : next.heads 1=c.heads 1+Int.ofNat m:=h1
    have sameTape : next.tape=c.tape:=echo
    have end0 : next.tape (0,next.heads 0)=some false:=by rw [sameTape,next0];exact left.2
    have end1 : next.tape (1,next.heads 1)=some false:=by rw [sameTape,next1];exact right.2
    have reverseMarks : ∀ i<m,next.tape (1,next.heads 1-1-Int.ofNat i)=some true:=by
      intro i hi
      rw [sameTape,next1]
      have index : m-1-i<m:=by omega
      have natEq : m-1-i+1+i=m:=by omega
      have castEq : Int.ofNat (m-1-i)+1+Int.ofNat i=Int.ofNat m:=by
        have eq:=congrArg Int.ofNat natEq
        simpa only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] using eq
      have addr : c.heads 1+Int.ofNat m-1-Int.ofNat i=c.heads 1+Int.ofNat (m-1-i):=by omega
      rw [addr]
      exact right.1 (m-1-i) index
    let u:=t-(max n m+1+1)
    have sum : t=(max n m+1)+1+u:=by dsimp [u];omega
    have short : u<m+2:=by dsimp [u];omega
    have live:=texHierarchyPhysicalFieldRewindFirstMaterial m next (decide (n=m)) rfl end0 end1 reverseMarks u short
    have measured : out=texHierarchyOrdinaryRetagMaterial Sum.inr
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) u next):=by
      unfold out
      rw [sum]
      exact texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalFieldCompareGateMaterial c
        (max n m+1) u (decide (n=m),0) first hit
    rw [measured]
    rcases live with eq|eq
    · change Sum.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) u next).state≠Sum.inr (b,2)
      rw [eq]
      intro impossible
      have pair:=Sum.inr.inj impossible
      have digit:=congrArg Prod.snd pair
      exact (by decide : (0:Fin 4)≠2) digit
    · change Sum.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) u next).state≠Sum.inr (b,2)
      rw [eq]
      intro impossible
      have pair:=Sum.inr.inj impossible
      have digit:=congrArg Prod.snd pair
      exact (by decide : (1:Fin 4)≠2) digit

end TwoTapes.Physical.Preparation
