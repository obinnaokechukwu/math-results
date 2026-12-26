module
public import WindowTexActualLateDirectIngressCodeThreeMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual late stationary-to-child code3 entrance keeps every
earlier parent B byte on all measured paid prefixes. Its genuine
read-only right seek proceeds to Bc-1, then exactly one paid opcode
writer acts at that reached address. -/
theorem texActualLateCodeThreeIngressPrefixBExteriorMaterial {a b r:Nat}
    (hb:0<b) (hr:0<r) (guide:Fin (r*UnitRulerB b)→Bool)
    (c:Configuration 2 a (r*UnitRulerB b)) (entry:c.state=0)
    (D Bc:Int) (atB:c.headB=D) (span:D≤Bc-1)
    (chart:∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB permit:Int→Prop) (park:ownsA c.headA)
    (corridor:∀ z,D≤z → z≤Bc-1 → ownsB z)
    (landing:ownsB Bc) (grant:permit (Bc-1)) :
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let advance:=texOriginalLateDirectIngressAuthor (a:=a) hb hr
    let T:=phaseSpliceTable near advance (1:Fin 2) (0:Fin 2)
    let R:=run T (phaseSpliceOldCfg 2 c)
    let len:=((Bc-1)-D).toNat+1
    ∀ t≤len+1,∀ z,z<Bc-1 → (R t).tapeB z=c.tapeB z := by
  intro near advance T R len
  have order:c.headB≤Bc-1 := atB.symm ▸ span
  have actualChart:∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1) := by
    rw [atB]
    exact chart
  have actualCorridor:∀ z,c.headB≤z → z≤Bc-1 → ownsB z := by
    rw [atB]
    exact corridor
  have measured:ReadOnlyBankRun near c len 1 c.headA (Bc-1) ownsA ownsB := by
    have h:=texOriginalRetainedActualParentRight guide c entry (Bc-1) order actualChart ownsA ownsB park actualCorridor
    rw [atB] at h
    exact h
  obtain ⟨pre,_post⟩:=runPhaseSpliceAtFirst near advance (1:Fin 2) (0:Fin 2) c len
    (congrArg Configuration.state measured.2.1) measured.1
  have echo:∀ q x y,id (near q x y).writeA=id x ∧ id (near q x y).writeB=id y := by
    intro q x y
    unfold near texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  have nearHeld:=texActualLateProjectedRowRunCustodyMaterial near id id echo c
  obtain ⟨_early,final,_visits,_code,_guide,_body,_grant⟩:=
    texOriginalLateDirectFromStationaryActuallyAuthorsAndEntersBc hb hr guide c entry D Bc atB span chart
      ownsA ownsB permit park corridor landing grant
  intro t ht z hz
  by_cases before:t≤len
  · have same:R t=phaseSpliceOldCfg 2 (run near c t):=pre t before
    rw [same]
    exact (nearHeld t).2 z
  · have atEnd:t=len+1 := by omega
    have atFinal : R (len+1)=⟨phaseSpliceNewMode 2 (1:Fin 2),c.tapeA,
      overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hb hr (c.tapeB (Bc-1))),c.headA,Bc⟩ := final
    rw [atEnd,atFinal]
    change overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hb hr (c.tapeB (Bc-1))) z=c.tapeB z
    rw [overwrite,ite_eq_right (ne_of_lt hz)]

end TwoTapes.Physical.Preparation
