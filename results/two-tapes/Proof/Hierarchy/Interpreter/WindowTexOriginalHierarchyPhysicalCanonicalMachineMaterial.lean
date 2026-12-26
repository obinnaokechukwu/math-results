module
public import WindowTexOriginalHierarchyCompleteDescriptionMaterial
public import WindowTexOriginalHierarchyLabeledRowGrammarMaterial
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A harmless finite alphabet expansion normalizes the three
distinguished symbols: physical blank code 0, input zero 1,
input one 2. Other original symbols are encoded above these.
No input-dependent alphabet or extra simulated work is used. -/
def texHierarchyCanonicalSymbolMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (s : Fin a) : Fin (a+3) :=
  if s=M.blank then 0 else if s=M.inputZero then 1 else if s=M.inputOne then 2 else ⟨s.val+3,by have h:=s.isLt;omega⟩

def texHierarchyCanonicalSymbolDecodeMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (s : Fin (a+3)) : Fin a :=
  if s=0 then M.blank else if s=1 then M.inputZero else if s=2 then M.inputOne
  else ⟨s.val-3,by have h:=s.isLt;have positive:=M.blank.isLt;omega⟩

theorem texHierarchyCanonicalSymbolRoundTripMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (s : Fin a) :
    texHierarchyCanonicalSymbolDecodeMaterial M (texHierarchyCanonicalSymbolMaterial M s)=s:=by
  by_cases b : s=M.blank
  · subst s;simp [texHierarchyCanonicalSymbolMaterial,texHierarchyCanonicalSymbolDecodeMaterial]
  · by_cases z : s=M.inputZero
    · subst s;simp [texHierarchyCanonicalSymbolMaterial,texHierarchyCanonicalSymbolDecodeMaterial,M.blankZero.symm]
    · by_cases o : s=M.inputOne
      · subst s
        have not0 : (2:Fin (a+3))≠0:=by
          intro eq;have v:=congrArg Fin.val eq;change 2=0 at v;omega
        have not1 : (2:Fin (a+3))≠1:=by
          intro eq;have v:=congrArg Fin.val eq;change 2=1 at v;omega
        simp [texHierarchyCanonicalSymbolMaterial,texHierarchyCanonicalSymbolDecodeMaterial,M.blankOne.symm,M.zeroOne.symm,not0,not1]
      · rw [texHierarchyCanonicalSymbolMaterial,ite_eq_right b,ite_eq_right z,ite_eq_right o]
        have n0 : (⟨s.val+3,by have h:=s.isLt;omega⟩:Fin (a+3))≠0:=by
          intro eq;have h:=congrArg Fin.val eq;change s.val+3=0 at h;omega
        have n1 : (⟨s.val+3,by have h:=s.isLt;omega⟩:Fin (a+3))≠1:=by
          intro eq;have h:=congrArg Fin.val eq;change s.val+3=1 at h;omega
        have n2 : (⟨s.val+3,by have h:=s.isLt;omega⟩:Fin (a+3))≠2:=by
          intro eq;have h:=congrArg Fin.val eq;change s.val+3=2 at h;omega
        rw [texHierarchyCanonicalSymbolDecodeMaterial,ite_eq_right n0,ite_eq_right n1,ite_eq_right n2]
        apply Fin.ext
        change s.val+3-3=s.val
        omega

def texHierarchyCanonicalStateMaterial {q : Nat} (s : Fin q) : Fin (q+3) :=
  ⟨s.val+3,by have h:=s.isLt;omega⟩

/-- A finite two-tape representative with fixed start 2, fixed
reject 0 and accept 1. State 2 enters the original initial
state in one stationary step. An old terminal state issues its
corresponding finite answer in one further stationary step.
Every old running transition has the exact old moves and
recoded write symbols. -/
def texHierarchyCanonicalMachineTableMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) :
    TexHierarchyOrdinaryTableMaterial 2 (Fin (q+3)) (Fin (a+3)) :=
  fun st xs=>
    if h01:st=0∨st=1 then ⟨st,xs,fun _=>.stay⟩
    else if h2:st=2 then ⟨texHierarchyCanonicalStateMaterial M.start,xs,fun _=>.stay⟩
    else
      let old : Fin q:=⟨st.val-3,by
        have h:=st.isLt
        have low : 3≤st.val:=by
          by_contra notLow
          have values : st.val=0∨st.val=1∨st.val=2:=by omega
          rcases values with eq|eq|eq
          · exact h01 (Or.inl (Fin.ext eq))
          · exact h01 (Or.inr (Fin.ext eq))
          · exact h2 (Fin.ext eq)
        omega⟩
      match M.answer old with
      | some b=>⟨if b then 1 else 0,xs,fun _=>.stay⟩
      | none=>
        let row:=M.table old (fun i=>texHierarchyCanonicalSymbolDecodeMaterial M (xs i))
        ⟨texHierarchyCanonicalStateMaterial row.state,fun i=>texHierarchyCanonicalSymbolMaterial M (row.write i),row.move⟩

def texHierarchyCanonicalConfigurationMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) :
    TexHierarchyOrdinaryConfigurationMaterial 2 (Fin (q+3)) (Fin (a+3)) :=
  ⟨texHierarchyCanonicalStateMaterial x.state,x.heads,fun z=>texHierarchyCanonicalSymbolMaterial M (x.tape z)⟩

theorem texHierarchyCanonicalRunningRowMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (st : Fin q) (scan : Fin 2→Fin a) (running : M.answer st=none):
    texHierarchyCanonicalMachineTableMaterial M (texHierarchyCanonicalStateMaterial st)
      (fun i=>texHierarchyCanonicalSymbolMaterial M (scan i))=
      ⟨texHierarchyCanonicalStateMaterial (M.table st scan).state,
        fun i=>texHierarchyCanonicalSymbolMaterial M ((M.table st scan).write i),(M.table st scan).move⟩:=by
  have n0 : texHierarchyCanonicalStateMaterial st≠0:=by
    intro eq;have h:=congrArg Fin.val eq;change st.val+3=0 at h;omega
  have n1 : texHierarchyCanonicalStateMaterial st≠1:=by
    intro eq;have h:=congrArg Fin.val eq;change st.val+3=1 at h;omega
  have n2 : texHierarchyCanonicalStateMaterial st≠2:=by
    intro eq;have h:=congrArg Fin.val eq;change st.val+3=2 at h;omega
  unfold texHierarchyCanonicalMachineTableMaterial
  rw [dite_eq_right (fun h=>h.elim n0 n1),dite_eq_right n2]
  have old : (⟨(texHierarchyCanonicalStateMaterial st).val-3,by have h:=st.isLt;change st.val+3-3<q;omega⟩:Fin q)=st:=by
    apply Fin.ext;change st.val+3-3=st.val;omega
  have scans : (fun i=>texHierarchyCanonicalSymbolDecodeMaterial M (texHierarchyCanonicalSymbolMaterial M (scan i)))=scan:=by
    funext i;exact texHierarchyCanonicalSymbolRoundTripMaterial M (scan i)
  dsimp only
  rw [old,running,scans]

/-- Actual one-step ordinary simulation on the canonically
renamed finite machine, no head or source-state relation
assumed beyond the explicit literal recoding. -/
theorem texHierarchyCanonicalRunningStepMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) (running : M.answer x.state=none):
    texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M) (texHierarchyCanonicalConfigurationMaterial M x)=
    texHierarchyCanonicalConfigurationMaterial M (texHierarchyOrdinaryStepMaterial M.table x):=by
  let scan:=texHierarchyOrdinaryScanMaterial x
  have scanEq : texHierarchyOrdinaryScanMaterial (texHierarchyCanonicalConfigurationMaterial M x)=
      (fun i=>texHierarchyCanonicalSymbolMaterial M (scan i)):=rfl
  unfold texHierarchyOrdinaryStepMaterial
  rw [scanEq]
  change (let r:=texHierarchyCanonicalMachineTableMaterial M (texHierarchyCanonicalStateMaterial x.state) (fun i=>texHierarchyCanonicalSymbolMaterial M (scan i))
    ; ⟨r.state,fun i=>x.heads i+(r.move i).offset,fun z=>if z.2=x.heads z.1 then r.write z.1 else texHierarchyCanonicalSymbolMaterial M (x.tape z)⟩ : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin (q+3)) (Fin (a+3)))=_
  rw [texHierarchyCanonicalRunningRowMaterial M x.state scan running]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    change (if z.2=x.heads z.1 then texHierarchyCanonicalSymbolMaterial M ((M.table x.state scan).write z.1)
      else texHierarchyCanonicalSymbolMaterial M (x.tape z))=
      texHierarchyCanonicalSymbolMaterial M (if z.2=x.heads z.1 then (M.table x.state scan).write z.1 else x.tape z)
    by_cases same : z.2=x.heads z.1 <;> simp [same]

/-- A binary description of the canonical ordinary machine in
the literal physical interpreter's new labeled-row format.
The integer width is the real finite alphabet size, bound
to the same actual label rows. This is a distinct legitimate
encoding, not an equality with the old unlabeled grammar. -/
def texHierarchyCanonicalPhysicalDescriptionMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a):List Bool :=
  texHierarchyDescriptionFieldsEncodeMaterial [a+3]++
    texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial (texHierarchyCanonicalMachineTableMaterial M))

end TwoTapes.Physical.Preparation
