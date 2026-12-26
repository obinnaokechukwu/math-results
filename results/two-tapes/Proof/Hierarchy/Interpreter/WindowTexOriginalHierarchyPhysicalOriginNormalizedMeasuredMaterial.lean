module
public import WindowTexOriginalHierarchyPhysicalOriginStampedGenMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalOriginDistanceMaterial (home h : Int) (side : Bool) (bound : Nat)
    (left : h<home → side=false) (right : home<h → side=true)
    (lo : home-Int.ofNat bound≤h) (hi : h≤home+Int.ofNat bound):
    ∃ d≤bound,h=if side then home+Int.ofNat d else home-Int.ofNat d:=by
  cases side with
  | false=>
    have near : h≤home:=by
      by_cases near : h≤home
      · exact near
      · have above : home<h:=by omega
        have impossible:=right above
        contradiction
    let d:=(home-h).toNat
    have cast : Int.ofNat d=home-h:=Int.toNat_of_nonneg (by omega)
    have small : d≤bound:=Int.ofNat_le.mp (by change Int.ofNat d≤Int.ofNat bound;rw [cast];omega)
    refine ⟨d,small,?_⟩
    simp only [Bool.false_eq_true,ite_false]
    rw [cast]
    omega
  | true=>
    have near : home≤h:=by
      by_cases near : home≤h
      · exact near
      · have below : h<home:=by omega
        have impossible:=left below
        contradiction
    let d:=(h-home).toNat
    have cast : Int.ofNat d=h-home:=Int.toNat_of_nonneg (by omega)
    have small : d≤bound:=Int.ofNat_le.mp (by change Int.ofNat d≤Int.ofNat bound;rw [cast];omega)
    refine ⟨d,small,?_⟩
    simp only [ite_true]
    rw [cast]
    omega

/-- Output-head normalization is an actual measured return,
not an assumption on the given constructor's terminal
head position. The tag is cleared on the real terminal row
and the original word at its home is unchanged. -/
theorem texHierarchyPhysicalOriginNormalizedMeasuredMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (n : Nat) (positive : 0<n) (atLeast : n≤g n)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Γ×Bool)) (entry : c.state=0)
    (input : ∀ z,(c.tape (⟨0,gp⟩,z)).1=if c.heads ⟨0,gp⟩≤z∧z<c.heads ⟨0,gp⟩+Int.ofNat n then C.mark else C.blank)
    (cold : ∀ i,i≠⟨0,gp⟩ → ∀ z,(c.tape (i,z)).1=C.blank)
    (fresh : ∀ i z,(c.tape (i,z)).2=false):
    let seed : TexHierarchyOrdinaryConfigurationMaterial p (TexHierarchyPhysicalOriginNormalControlMaterial Q) (Γ×Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    ∃ paid≤(2*C.constant+4)*g n,
      let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalOriginNormalizedTableMaterial C.table C.entry C.stop C.output)) paid seed
      out.state=.inr (.inr ()) ∧
      (∀ i≤g n,out.tape (C.output,out.heads C.output+Int.ofNat i)=if i<g n then (C.mark,false) else (C.blank,false)) ∧
      (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalOriginNormalizedTableMaterial C.table C.entry C.stop C.output)) t seed).state≠.inr (.inr ())):=by
  intro seed
  let A:=texHierarchyPhysicalOriginStampedGeneratorMaterial C.table C.entry C.output
  let B:=texHierarchyPhysicalOriginReturnTableMaterial (Γ:=Γ) C.output
  let home:=c.heads C.output
  obtain ⟨cut,_bill,genPaid,genBill,cutEq,side,done,marks,tags,L,R,lo,hi,early⟩:=
    texHierarchyPhysicalOriginStampedGenMeasuredMaterial g gp C n positive c entry input cold fresh
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) cut (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  obtain ⟨d,small,head⟩:=texHierarchyPhysicalOriginDistanceMaterial home (mid.heads C.output) side genPaid L R lo hi
  have hit : texHierarchyPhysicalOriginTrackedGateMaterial C.stop mid.state=some (.inl side):=by
    rw [show mid.state=.inr (C.stop,side) from done]
    simp [texHierarchyPhysicalOriginTrackedGateMaterial]
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Bool⊕Unit) (Γ×Bool):=⟨.inl side,mid.heads,mid.tape⟩
  have tag : ∀ z,(next.tape (C.output,z)).2=decide (z=home):=by
    intro z
    have eq:=tags C.output z
    change (next.tape (C.output,z)).2=decide (z=home)
    simpa using eq
  obtain ⟨term,heads,held,rightFirst⟩:=texHierarchyPhysicalOriginReturnMaterial C.output home d side next rfl head tag
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) (d+1) next
  let paid:=cut+1+(d+1)
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
    (texHierarchyPhysicalOriginNormalizedTableMaterial C.table C.entry C.stop C.output)) paid seed
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B (texHierarchyPhysicalOriginTrackedGateMaterial C.stop)
      (texHierarchyOrdinaryRetagMaterial Sum.inl c) cut (d+1) (.inl side) early hit
  refine ⟨paid,?_,?_,?_,?_⟩
  · have gpos : 1≤g n:=by omega
    dsimp only [paid]
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · change out.state=.inr (.inr ())
    rw [actual];exact congrArg Sum.inr term
  · intro i hiI
    change out.tape (C.output,out.heads C.output+Int.ofNat i)=if i<g n then (C.mark,false) else (C.blank,false)
    rw [actual]
    have hFinal : final.heads C.output=home:=by
      have h:=heads C.output
      rw [ite_eq_left rfl] at h
      exact h
    change final.tape (C.output,final.heads C.output+Int.ofNat i)=_
    rw [hFinal]
    let z:=home+Int.ofNat i
    have cell : final.tape (C.output,z)=
        if C.output=C.output∧z=home then ((mid.tape (C.output,z)).1,false) else mid.tape (C.output,z):=held C.output z
    have glyph : (mid.tape (C.output,z)).1=if i<g n then C.mark else C.blank:=marks i hiI
    have marker :=tags C.output z
    change (mid.tape (C.output,z)).2=decide (C.output=C.output∧z=home) at marker
    change final.tape (C.output,z)=_
    rw [cell]
    by_cases atHome : z=home
    · rw [ite_eq_left ⟨rfl,atHome⟩,glyph]
      by_cases before : i<g n <;> simp [before]
    · rw [ite_eq_right (fun eq=>atHome eq.2)]
      have clean : (mid.tape (C.output,z)).2=false:=by rw [marker];simp [atHome]
      apply Prod.ext
      · by_cases before : i<g n <;> simp [before,glyph]
      · by_cases before : i<g n <;> simp [before,clean]
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B (texHierarchyPhysicalOriginTrackedGateMaterial C.stop)
      (texHierarchyOrdinaryRetagMaterial Sum.inl c) cut (d+1) (.inl side) early hit
      (fun st=>st=.inr ()) (fun j hj=>rightFirst j hj) t ht) ⟨.inr (),impossible,rfl⟩

/-- The conventional fixed Γ generator with output anchored
at its designated input origin is converted to the precise
ready-headed constructibility contract. The machine only
adds one Boolean tape field and fixed finite control.
Actual mark count and one-cell delimiter are unchanged. -/
def texHierarchyPhysicalOriginNormalizeConstructorMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):
    TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p (TexHierarchyPhysicalOriginNormalControlMaterial Q) (Γ×Bool) g gp where
  table:=texHierarchyPhysicalOriginNormalizedTableMaterial C.table C.entry C.stop C.output
  entry:=.inl (.inl 0)
  stop:=.inr (.inr ())
  output:=C.output
  mark:=(C.mark,false)
  blank:=(C.blank,false)
  apart:=fun eq=>C.apart (congrArg Prod.fst eq)
  constant:=2*C.constant+4
  measured:=by
    intro n positive c entry input cold
    let seed : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Γ×Bool):=⟨0,c.heads,c.tape⟩
    have inputRaw : ∀ z,(seed.tape (⟨0,gp⟩,z)).1=if seed.heads ⟨0,gp⟩≤z∧z<seed.heads ⟨0,gp⟩+Int.ofNat n then C.mark else C.blank:=by
      intro z
      have h:=input z
      by_cases inside : seed.heads ⟨0,gp⟩≤z∧z<seed.heads ⟨0,gp⟩+Int.ofNat n
      · exact (congrArg Prod.fst (h.trans (ite_eq_left inside))).trans (ite_eq_left inside).symm
      · exact (congrArg Prod.fst (h.trans (ite_eq_right inside))).trans (ite_eq_right inside).symm
    have coldRaw : ∀ i,i≠⟨0,gp⟩ → ∀ z,(seed.tape (i,z)).1=C.blank:=
      fun i hi z=>congrArg Prod.fst (cold i hi z)
    have fresh : ∀ i z,(seed.tape (i,z)).2=false:=by
      intro i z
      by_cases atInput : i=⟨0,gp⟩
      · subst i
        have h:=input z
        by_cases inside : seed.heads ⟨0,gp⟩≤z∧z<seed.heads ⟨0,gp⟩+Int.ofNat n
        · exact congrArg Prod.snd (h.trans (ite_eq_left inside))
        · exact congrArg Prod.snd (h.trans (ite_eq_right inside))
      · exact congrArg Prod.snd (cold i atInput z)
    have same : texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl seed)=c:=by
      apply texHierarchyOrdinaryConfigurationExtMaterial
      · exact entry.symm
      · rfl
      · rfl
    obtain ⟨paid,bill,term,marks,first⟩:=texHierarchyPhysicalOriginNormalizedMeasuredMaterial g gp C n positive (atLeast n) seed rfl inputRaw coldRaw fresh
    rw [same] at term marks first
    exact ⟨paid,bill,term,marks,first⟩

end TwoTapes.Physical.Preparation
