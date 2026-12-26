module
public import WindowTexOriginalHierarchyPhysicalAlphabetDiagonalTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalAlphabetColdRawMaterial {Γ : Type} (blank : Γ) (p : Nat) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 4) (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
  ⟨0,fun _=>0,fun z=>⟨blank,false,if z.1=texHierarchyPhysicalAlphabetInputSourceMaterial p ∧ 0≤z.2 then bits[z.2.toNat]? else none⟩⟩

def texHierarchyPhysicalAlphabetDiagonalColdMaterial {Γ : Type} (blank : Γ) (p : Nat) (Q : Type) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q) (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
  texHierarchyOrdinaryRetagMaterial (fun _=>.inl 0) (texHierarchyPhysicalAlphabetColdRawMaterial blank p bits)

theorem texHierarchyPhysicalAlphabetColdChartMaterial {Γ : Type} (blank : Γ) (p : Nat) (bits : List Bool):
    let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
    let raw:=texHierarchyPhysicalAlphabetColdRawMaterial blank p bits
    (∀ i<bits.length,(raw.tape (source,raw.heads source+Int.ofNat i)).2.2=bits[i]?) ∧
    (raw.tape (source,raw.heads source+Int.ofNat bits.length)).2.2=none ∧ (raw.tape (source,raw.heads source-1)).2.2=none ∧
    (∀ i,i≠source → ∀ z,(raw.tape (i,z)).2.2=none):=by
  intro source raw
  refine ⟨?_,?_,?_,?_⟩
  · intro i _hi
    change (if source=source ∧ 0≤0+Int.ofNat i then bits[(0+Int.ofNat i).toNat]? else none)=bits[i]?
    rw [Int.zero_add,ite_eq_left ⟨rfl,Int.natCast_nonneg _⟩]
    rfl
  · change (if source=source ∧ 0≤0+Int.ofNat bits.length then bits[(0+Int.ofNat bits.length).toNat]? else none)=none
    rw [Int.zero_add,ite_eq_left ⟨rfl,Int.natCast_nonneg _⟩]
    change bits[bits.length]?=none
    exact List.getElem?_eq_none (Nat.le_refl _)
  · change (if source=source ∧ 0≤(0:Int)-1 then bits[((0:Int)-1).toNat]? else none)=none
    rw [ite_eq_right (by intro h;have neg:=h.2;omega)]
  · intro i hi z
    change (if i=source∧0≤z then bits[z.toNat]? else none)=none
    rw [ite_eq_right (fun h=>hi h.1)]

theorem texHierarchyPhysicalAlphabetDiagonalLaunchMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (bits : List Bool) (positive : 0<bits.length) (t : Nat):
    let raw:=texHierarchyPhysicalAlphabetColdRawMaterial C.blank p bits
    let seed : TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalAlphabetPhaseControlMaterial Q) (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw))
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
      (1+t) (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)=
      texHierarchyOrdinaryRetagMaterial Sum.inr (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) t seed):=by
  intro raw seed
  let c:=texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits
  let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
  have loaded:=(texHierarchyPhysicalAlphabetColdChartMaterial C.blank p bits).1 0 positive
  have bit0 : (c.tape (source,c.heads source)).2.2≠none:=by
    change (c.tape (source,c.heads source+0)).2.2=bits[0]? at loaded
    rw [Int.add_zero] at loaded
    rw [loaded,List.getElem?_eq_getElem positive]
    exact Option.some_ne_none _
  have launchRow : texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (.inl (.inl (.inl 0))),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    change texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C (.inl 0) (texHierarchyOrdinaryScanMaterial c)=_
    simp [texHierarchyPhysicalAlphabetDiagonalTableMaterial,texHierarchyOrdinaryScanMaterial,source,bit0]
  have launch : texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C) c=
    texHierarchyOrdinaryRetagMaterial Sum.inr seed:=texHierarchyOrdinaryEchoRetagStepMaterial _ c _ launchRow
  change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) (1+t) c=_
  rw [texHierarchyPrimitiveRunAppendMaterial]
  change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) t
    (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C) c)=_
  rw [launch,texHierarchyPhysicalAlphabetDiagonalPhaseReplayMaterial]

def texHierarchyPhysicalAlphabetBudgetMaterial {p : Nat} {Q Γ : Type}
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp) (n : Nat):Nat:=
  (C.constant+16)*g n+1

theorem texHierarchyPhysicalAlphabetColdTotalMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) (bits : List Bool):
    ∃ paid≤texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length,∃ verdict,
      texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
          paid (texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits)).state=some verdict:=by
  by_cases empty : bits.length=0
  · have eq : bits=[]:=by
      cases bits with
      | nil=>rfl
      | cons a tail=>simp at empty
    refine ⟨1,?_,false,?_⟩
    · unfold texHierarchyPhysicalAlphabetBudgetMaterial;omega
    · subst bits
      let c:=texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q []
      let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
      have emptyRead : (c.tape (source,c.heads source)).2.2=none:=by
        have h:=(texHierarchyPhysicalAlphabetColdChartMaterial C.blank p []).2.1
        change (c.tape (source,c.heads source+0)).2.2=none at h
        rw [Int.add_zero] at h
        exact h
      have row : (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C c.state
          (texHierarchyOrdinaryScanMaterial c)).state=.inl 1:=by
        change (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C (.inl 0)
          (texHierarchyOrdinaryScanMaterial c)).state=.inl 1
        simp [texHierarchyPhysicalAlphabetDiagonalTableMaterial,texHierarchyOrdinaryScanMaterial,source,emptyRead]
      change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C c.state (texHierarchyOrdinaryScanMaterial c)).state=some false
      rw [row];rfl
  · let n:=bits.length
    have positive : 0<n:=by dsimp [n];omega
    let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
    let raw:=texHierarchyPhysicalAlphabetColdRawMaterial C.blank p bits
    obtain ⟨loaded,delimiter,_home,cold⟩:=texHierarchyPhysicalAlphabetColdChartMaterial C.blank p bits
    have input : ∀ i<n,(raw.tape (source,raw.heads source+Int.ofNat i)).2.2≠none:=by
      intro i hi
      rw [loaded i hi,List.getElem?_eq_getElem hi]
      exact Option.some_ne_none _
    obtain ⟨cut,_clockBill,done,bill,_marks,_sourceHead,_sourceEcho,_coldWork⟩:=
      texHierarchyPhysicalAlphabetPhaseRunMaterial g gp C n positive (atLeast n) raw rfl input delimiter cold (fun _ _=>rfl) (fun _ _ _=>rfl)
    let seed : TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalAlphabetPrepControlMaterial⊕Q) (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw)
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)) cut seed
    let projected:=texHierarchyOrdinaryFieldProjectMaterial (texHierarchyPhysicalClockRigGetMaterial C.mark (Fin.castAdd 14 C.output)) mid
    let rig:=texHierarchyPhysicalConstructibleRigClockRawMaterial C.output projected
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) (g n) rig
    let paid:=cut+1+(r.paid+1)
    refine ⟨1+paid,?_,texHierarchyClockVerdictMaterial r.decision,?_⟩
    · have bound : paid≤(C.constant+15)*g n:=bill
      unfold texHierarchyPhysicalAlphabetBudgetMaterial
      change 1+paid≤(C.constant+16)*g n+1
      rw [Nat.add_mul] at bound ⊢
      omega
    · rw [texHierarchyPhysicalAlphabetDiagonalLaunchMaterial g gp C bits positive paid]
      change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
          (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state)=_
      rw [done];rfl

end TwoTapes.Physical.Preparation
