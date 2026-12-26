module
public import WindowTexOriginalHierarchyPhysicalUnaryAppendMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalUnaryAppendHomeGateMaterial (st : Fin 4):Option (Fin 4):=
  if st=2 then some 0 else none

def texHierarchyPhysicalUnaryAppendHomeTableMaterial {p : Nat} (head : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 4⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryAppendTableMaterial head)
    (texHierarchyPhysicalUnaryHomeTableMaterial head) texHierarchyPhysicalUnaryAppendHomeGateMaterial

/-- The actual first paid unary append row is mode 1; no
complete append terminal appears at clocks zero or one. -/
theorem texHierarchyPhysicalUnaryAppendFirstMaterial {p : Nat} (head : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0) (delimiter : c.tape (head,c.heads head)=some false)
    (t : Nat) (before : t<2):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryAppendTableMaterial head)) t c).state≠2 :=by
  have which : t=0∨t=1:=by omega
  rcases which with rfl|rfl
  · change c.state≠2
    rw [mode]
    decide
  · change (texHierarchyPhysicalUnaryAppendTableMaterial head c.state (texHierarchyOrdinaryScanMaterial c)).state≠2
    rw [mode]
    simp [texHierarchyPhysicalUnaryAppendTableMaterial,texHierarchyOrdinaryScanMaterial,delimiter]

/-- Append one mark to the physically attained unary delimiter,
then return to the original operand start by the actual home
bank. The next candidate's n+1 marks and new delimiter are
genuinely authored. No other tape or head changes, and the
measured terminal is first. -/
theorem texHierarchyPhysicalUnaryAppendHomeMaterial {p : Nat} (head : Fin p) (n : Nat) (start : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool))
    (mode : c.state=0) (atEnd : c.heads head=start+Int.ofNat n)
    (marks : ∀ i<n,c.tape (head,start+Int.ofNat i)=some true)
    (delimiter : c.tape (head,c.heads head)=some false)
    (sentinel : c.tape (head,start-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryAppendHomeTableMaterial head))
      (2+1+(n+1+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads head=start ∧
    (∀ i<n+1,out.tape (head,start+Int.ofNat i)=some true) ∧
    out.tape (head,start+Int.ofNat (n+1))=some false ∧ out.tape (head,start-1)=none ∧
    (∀ i,i≠head → out.heads i=c.heads i) ∧ (∀ i,i≠head → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2+1+(n+1+2),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryAppendHomeTableMaterial head))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro out
  let T:=texHierarchyPhysicalUnaryAppendTableMaterial head
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial head
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 2 c
  obtain ⟨done,h,parked,output,other⟩:=texHierarchyPhysicalUnaryAppendMaterial head c mode delimiter
  have early : ∀ t<2,texHierarchyPhysicalUnaryAppendHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2:=
      texHierarchyPhysicalUnaryAppendFirstMaterial head c mode delimiter t ht
    unfold texHierarchyPhysicalUnaryAppendHomeGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalUnaryAppendHomeGateMaterial mid.state=some 0:=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHead : next.heads head=start+Int.ofNat (n+1):=by
    have h' : next.heads head=c.heads head+1:=h
    rw [h',atEnd]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  have nextRead (z : Int) : next.tape (head,z)=if z=c.heads head+1 then some false else
      if z=c.heads head then some true else c.tape (head,z):=output z
  have nextMarks : ∀ i<n+1,next.tape (head,start+Int.ofNat i)=some true:=by
    intro i hi
    rw [nextRead,atEnd]
    have notNew : start+Int.ofNat i≠start+Int.ofNat n+1:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_right notNew]
    by_cases last : i=n
    · have same : start+Int.ofNat i=start+Int.ofNat n:=by rw [last]
      rw [ite_eq_left same]
    · have different : start+Int.ofNat i≠start+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
      rw [ite_eq_right different]
      exact marks i (by omega)
  have nextEnd : next.tape (head,start+Int.ofNat (n+1))=some false:=by
    rw [nextRead,atEnd]
    have same : start+Int.ofNat (n+1)=start+Int.ofNat n+1:=by simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
    rw [ite_eq_left same]
  have nextSentinel : next.tape (head,start-1)=none:=by
    rw [nextRead,atEnd]
    have nonnegative : 0≤Int.ofNat n:=Int.natCast_nonneg n
    have older : start-1≠start+Int.ofNat n:=by omega
    have newer : start-1≠start+Int.ofNat n+1:=by omega
    rw [ite_eq_right newer,ite_eq_right older]
    exact sentinel
  obtain ⟨homeDone,homeHead,homeParked,homeTape,homeFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial head (n+1) start next rfl nextHead nextMarks nextSentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+1+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalUnaryAppendHomeGateMaterial c 2 (n+1+2) 0 early hit
  rw [actual]
  refine ⟨congrArg Sum.inr homeDone,homeHead,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (congrFun homeTape (head,start+Int.ofNat i)).trans (nextMarks i hi)
  · exact (congrFun homeTape (head,start+Int.ofNat (n+1))).trans nextEnd
  · exact (congrFun homeTape (head,start-1)).trans nextSentinel
  · intro i notHead
    exact (homeParked i notHead).trans (parked i notHead)
  · intro i notHead z
    exact (congrFun homeTape (i,z)).trans (other i notHead z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalUnaryAppendHomeGateMaterial c 2 (n+1+2) 0
      early hit (fun q=>q=2) (fun j hj=>homeFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
