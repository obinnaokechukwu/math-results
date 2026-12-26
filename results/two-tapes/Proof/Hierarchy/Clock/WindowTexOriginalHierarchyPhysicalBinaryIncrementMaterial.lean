module
public import WindowTexOriginalHierarchyPhysicalBinaryCounterRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalBinaryCarrySweepMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalBinaryRewindStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=2) (bit : c.tape (1,c.heads 1)=some false):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial c=
      ⟨2,fun i=>c.heads i+((if i=0 then .stay else .left):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  exact texHierarchyBinaryCounterRewindRowMaterial _ false bit

/-- The actual read-only return over r zero cells just authored
by the carry sweep. No input consumption or tape change during
these r physical left strokes. -/
theorem texHierarchyPhysicalBinaryRewindSweepMaterial (r : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=2) (zeros : ∀ j<r,c.tape (1,c.heads 1-Int.ofNat j)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) r c
    out.state=2 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1-Int.ofNat r ∧ out.tape=c.tape :=by
  induction r generalizing c with
  | zero=>exact ⟨mode,rfl,(Int.sub_zero _).symm,rfl⟩
  | succ r ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) r c
    obtain ⟨live,h0,h1,echo⟩:=ih c mode (fun j hj=>zeros j (by omega))
    have bit : before.tape (1,before.heads 1)=some false:=by rw [echo,h1];exact zeros r (by omega)
    have next:=texHierarchyPhysicalBinaryRewindStepMaterial before live bit
    have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ r c
    rw [same,next]
    refine ⟨rfl,?_,?_,echo⟩
    · change before.heads 0+0=c.heads 0
      rw [Int.add_zero,h0]
    · change before.heads 1+(-1)=c.heads 1-Int.ofNat (r+1)
      rw [h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One paid increment from actual unary input to actual binary
counter. The carry length r is a measured chart parameter, never
a control-state counter. Exactly 2*r+3 primitive physical ticks
consume one input mark, reset the low ones, write the terminating
one, and return to the previous low-order physical head. -/
theorem texHierarchyPhysicalBinaryIncrementMaterial (r : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : c.tape (0,c.heads 0)=some true)
    (ones : ∀ j<r,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (stop : c.tape (1,c.heads 1+Int.ofNat r)≠some true)
    (sentinel : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) (2*r+3) c
    out.state=0 ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1+Int.ofNat r then some true else
      if c.heads 1≤z∧z<c.heads 1+Int.ofNat r then some false else c.tape (1,z)) :=by
  intro out
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial
  let c1:=step c
  have gateRow : texHierarchyPhysicalBinaryCounterTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=0 then .right else .stay⟩:=by
    rw [mode]
    exact texHierarchyBinaryCounterInputRowMaterial _ input
  have gate : c1=⟨1,fun i=>c.heads i+((if i=0 then .right else .stay):Motion).offset,c.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial _ c 1 _ gateRow
  have mode1 : c1.state=1:=by rw [gate]
  have gate0 : c1.heads 0=c.heads 0+1:=congrArg (fun x=>x.heads 0) gate
  have gate1 : c1.heads 1=c.heads 1:=by rw [gate];exact Int.add_zero _
  have gateTape : c1.tape=c.tape:=by rw [gate]
  have chart : ∀ j<r,c1.tape (1,c1.heads 1+Int.ofNat j)=some true:=by
    intro j hj
    rw [gateTape,gate1]
    exact ones j hj
  let c2:=texHierarchyPrimitiveRunMaterial step r c1
  obtain ⟨mode2,carry0,carry1,carrySource,carryTape⟩:=texHierarchyPhysicalBinaryCarrySweepMaterial r c1 mode1 chart
  have head2 : c2.heads 1=c.heads 1+Int.ofNat r:=carry1.trans (by rw [gate1])
  have stopRead : c2.tape (1,c2.heads 1)≠some true:=by
    rw [head2,carryTape,gate1,gateTape]
    have outside : ¬(c.heads 1≤c.heads 1+Int.ofNat r∧c.heads 1+Int.ofNat r<c.heads 1+Int.ofNat r):=by omega
    rw [ite_eq_right outside]
    exact stop
  let c3:=step c2
  have stopRow : texHierarchyPhysicalBinaryCounterTableMaterial c2.state (texHierarchyOrdinaryScanMaterial c2)=
      ⟨2,fun i=>if i=0 then texHierarchyOrdinaryScanMaterial c2 0 else some true,
        fun i=>if i=0 then .stay else .left⟩:=by
    rw [mode2]
    exact texHierarchyBinaryCounterWriteRowMaterial _ stopRead
  obtain ⟨mode3,write0,write1,writeSource,writeTape⟩:=texHierarchyOrdinaryCounterWriteStepMaterial
    texHierarchyPhysicalBinaryCounterTableMaterial c2 2 (some true) _ stopRow
  have head3 : c3.heads 1=c.heads 1+Int.ofNat r-1:=by
    have physical : c3.heads 1=c2.heads 1+(-1):=write1
    rw [physical,head2]
    omega
  have zeros : ∀ j<r,c3.tape (1,c3.heads 1-Int.ofNat j)=some false:=by
    intro j hj
    rw [head3,writeTape,head2]
    have notEnd : c.heads 1+Int.ofNat r-1-Int.ofNat j≠c.heads 1+Int.ofNat r:=by
      have nonnegative : 0≤Int.ofNat j:=Int.natCast_nonneg j
      omega
    rw [ite_eq_right notEnd,carryTape,gate1]
    have inside : c.heads 1≤c.heads 1+Int.ofNat r-1-Int.ofNat j∧
        c.heads 1+Int.ofNat r-1-Int.ofNat j<c.heads 1+Int.ofNat r:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_left inside]
  let c4:=texHierarchyPrimitiveRunMaterial step r c3
  obtain ⟨mode4,rewind0,rewind1,rewindTape⟩:=texHierarchyPhysicalBinaryRewindSweepMaterial r c3 mode3 zeros
  have leftHead : c4.heads 1=c.heads 1-1:=by rw [rewind1,head3];omega
  have homeRead : c4.tape (1,c4.heads 1)=none:=by
    rw [rewindTape,leftHead,writeTape,head2]
    have notEnd : c.heads 1-1≠c.heads 1+Int.ofNat r:=by
      have nonnegative : 0≤Int.ofNat r:=Int.natCast_nonneg r
      omega
    rw [ite_eq_right notEnd,carryTape,gate1]
    have outside : ¬(c.heads 1≤c.heads 1-1∧c.heads 1-1<c.heads 1+Int.ofNat r):=by omega
    rw [ite_eq_right outside,gateTape]
    exact sentinel
  let c5:=step c4
  have homeRow : texHierarchyPhysicalBinaryCounterTableMaterial c4.state (texHierarchyOrdinaryScanMaterial c4)=
      ⟨0,texHierarchyOrdinaryScanMaterial c4,fun i=>if i=0 then .stay else .right⟩:=by
    rw [mode4]
    exact texHierarchyBinaryCounterHomeRowMaterial _ homeRead
  have home : c5=⟨0,fun i=>c4.heads i+((if i=0 then .stay else .right):Motion).offset,c4.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial _ c4 0 _ homeRow
  have paid1 : texHierarchyPrimitiveRunMaterial step 1 c=c1:=rfl
  have paid2 : texHierarchyPrimitiveRunMaterial step (1+r) c=c2:=by rw [texHierarchyPrimitiveRunAppendMaterial,paid1]
  have paid3 : texHierarchyPrimitiveRunMaterial step (1+r+1) c=c3:=by rw [texHierarchyPrimitiveRunAppendMaterial,paid2];rfl
  have paid4 : texHierarchyPrimitiveRunMaterial step (1+r+1+r) c=c4:=by rw [texHierarchyPrimitiveRunAppendMaterial,paid3]
  have paid5 : texHierarchyPrimitiveRunMaterial step (1+r+1+r+1) c=c5:=by rw [texHierarchyPrimitiveRunAppendMaterial,paid4];rfl
  have count : 1+r+1+r+1=2*r+3:=by omega
  rw [count] at paid5
  have reached : out=c5:=paid5
  rw [reached,home]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change c4.heads 0+0=c.heads 0+1
    rw [Int.add_zero,rewind0]
    have same3 : c3.heads 0=c2.heads 0:=write0.trans (Int.add_zero _)
    rw [same3,carry0,gate0]
  · change c4.heads 1+1=c.heads 1
    rw [leftHead]
    omega
  · intro z
    rw [rewindTape,writeSource,carrySource,gateTape]
  · intro z
    rw [rewindTape,writeTape,head2,carryTape,gate1,gateTape]

end TwoTapes.Physical.Preparation
