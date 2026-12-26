module
public import UpperPhysicalClockTreeOriginalNodeDistinctPaths
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Schedule

/-- Exact scheduled shape of an actual measured tree: every genuine
internal node has the prescribed exponent-width and arity at its
level, and every leaf is at the true terminal level H. This is a
physical construction premise, to be obtained from the actual
recursive controller; it is not inferred from the clock invoice. -/
inductive ClockTree.TexCanonicalShape (H : Nat) (width arity : Nat→Nat) :
    Nat→ClockTree→Prop
  | leaf (level u v : Nat) (endLevel : level=H) : TexCanonicalShape H width arity level (.leaf u v)
  | fork (level u v L b : Nat) (failed : Bool) (kids : Fin b→ClockTree)
      (internal : level<H) (actualWidth : L=width level) (actualArity : b=arity level)
      (children : ∀ j,TexCanonicalShape H width arity (level+1) (kids j)) :
      TexCanonicalShape H width arity level (.fork u v L b failed kids)

def texClockMixedDigits (arity : Nat→Nat) (level : Nat) : List Nat→Prop
  | [] => True
  | j::rest => j<arity level ∧ texClockMixedDigits arity (level+1) rest

def texClockMixedRow (arity : Nat→Nat) (level row : Nat) : List Nat→Nat
  | [] => row
  | j::rest => texClockMixedRow arity (level+1) (row*arity level+j) rest

/-- Mixed-radix row coordinates are injective for equal-depth legal
actual child paths. Proved by recovering the predecessor row and
digit after equality of the shorter tails; no arbitrary numeric
hash/cast and no assumption of fixed runtime branching factor. -/
theorem texClockMixedRowInjective (arity : Nat→Nat) (a : List Nat) :
    ∀ (b : List Nat) (level q r : Nat),
      a.length=b.length → texClockMixedDigits arity level a → texClockMixedDigits arity level b →
      texClockMixedRow arity level q a=texClockMixedRow arity level r b →
      q=r ∧ a=b := by
  induction a with
  | nil =>
    intro b level q r length validA validB eq
    cases b with
    | nil => exact ⟨eq,rfl⟩
    | cons i rest => simp at length
  | cons j tail ih =>
    intro b level q r length validA validB eq
    cases b with
    | nil => simp at length
    | cons i rest =>
      change j<arity level ∧ texClockMixedDigits arity (level+1) tail at validA
      change i<arity level ∧ texClockMixedDigits arity (level+1) rest at validB
      change texClockMixedRow arity (level+1) (q*arity level+j) tail=
        texClockMixedRow arity (level+1) (r*arity level+i) rest at eq
      have len : tail.length=rest.length := by
        simp only [List.length_cons] at length
        omega
      obtain ⟨previous,paths⟩ := ih rest (level+1) (q*arity level+j) (r*arity level+i)
        len validA.2 validB.2 eq
      have sameQ : q=r := by
        by_cases smaller : q<r
        · have h : (q+1)*arity level≤r*arity level := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul,Nat.one_mul] at h
          omega
        · by_cases larger : r<q
          · have h : (r+1)*arity level≤q*arity level := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul,Nat.one_mul] at h
            omega
          · omega
      subst r
      have sameDigit : j=i := by omega
      subst i
      subst rest
      exact ⟨rfl,rfl⟩

/-- Every real census node has its exact level/width/arity and
legal mixed-radix path in the physical scheduled tree. -/
theorem ClockTree.TexCanonicalShape.texOriginalNodeCoordinates
    {H : Nat} {width arity : Nat→Nat} {level : Nat} {t : ClockTree}
    (shape : ClockTree.TexCanonicalShape H width arity level t) :
    ∀ (path : List Nat) (row : Nat) (node : TexOriginalClockNode),
      node∈t.texOriginalNodeRows path level row →
      ∃ suffix : List Nat,node.path=path++suffix ∧ node.level=level+suffix.length ∧
        node.level<H ∧ node.width=width node.level ∧ node.arity=arity node.level ∧
        texClockMixedDigits arity level suffix ∧ node.row=texClockMixedRow arity level row suffix := by
  induction shape with
  | leaf level u v endLevel =>
    intro path row node mem
    simp [ClockTree.texOriginalNodeRows] at mem
  | fork level u v L b failed kids internal actualWidth actualArity children ih =>
    intro path row node mem
    rw [ClockTree.texOriginalNodeRows,List.mem_cons] at mem
    rcases mem with here|later
    · subst node
      exact ⟨[],by simp,by simp,internal,actualWidth,actualArity,by trivial,rfl⟩
    · obtain ⟨j,hj,child⟩ := (texClockNodeListsMember _ b node).1 later
      simp only [dite_eq_left hj] at child
      obtain ⟨suffix,hp,hl,hH,hw,ha,valid,code⟩ := ih ⟨j,hj⟩ (path++[j]) (row*b+j) node child
      refine ⟨j::suffix,by simpa only [List.append_assoc,List.singleton_append] using hp,?_,hH,hw,ha,?_,?_⟩
      · rw [hl,List.length_cons]
        omega
      · exact ⟨by simpa only [actualArity] using hj,valid⟩
      · change node.row=texClockMixedRow arity (level+1) (row*arity level+j) suffix
        simpa only [actualArity] using code

/-- Ordered row bound from the genuine per-level row recurrence. -/
theorem texClockMixedRowBound (arity rows : Nat→Nat) (H : Nat)
    (recurrence : ∀ level<H,rows (level+1)=rows level*arity level) (digits : List Nat) :
    ∀ level q,level+digits.length≤H→q<rows level→texClockMixedDigits arity level digits→
      texClockMixedRow arity level q digits<rows (level+digits.length) := by
  induction digits with
  | nil =>
    intro level q _height hq _valid
    simpa only [texClockMixedRow,List.length_nil,Nat.add_zero] using hq
  | cons j rest ih =>
    intro level q height hq valid
    change j<arity level ∧ texClockMixedDigits arity (level+1) rest at valid
    have h : (q+1)*arity level≤rows level*arity level := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have live : level<H := by
      simp only [List.length_cons] at height
      omega
    have next : q*arity level+j<rows (level+1) := by rw [recurrence level live]; omega
    have tailHeight : level+1+rest.length≤H := by
      simp only [List.length_cons] at height
      omega
    have tail := ih (level+1) (q*arity level+j) tailHeight next valid.2
    have index : level+1+rest.length=level+(j::rest).length := by simp only [List.length_cons]; omega
    rw [index] at tail
    exact tail

def texOriginalClockNodeTag (node : TexOriginalClockNode) : Σ _ : Nat,Nat :=
  ⟨node.level,node.row⟩

/-- The actual scheduled tree census has injective canonical tags
and valid level/row ranges. The proof is from true child paths,
not supplied tag injection or a new event set. -/
theorem ClockTree.TexCanonicalShape.texOriginalNodeTagAndGeometry
    {H : Nat} {width arity rows : Nat→Nat} {t : ClockTree}
    (shape : ClockTree.TexCanonicalShape H width arity 0 t)
    (root : 0<rows 0) (recurrence : ∀ level<H,rows (level+1)=rows level*arity level) :
    (∀ x∈t.texOriginalNodeRows [] 0 0,
      x.level<H ∧ x.row<rows x.level ∧ x.width=width x.level ∧ x.arity=arity x.level) ∧
    (∀ x∈t.texOriginalNodeRows [] 0 0,∀ y∈t.texOriginalNodeRows [] 0 0,
      texOriginalClockNodeTag x=texOriginalClockNodeTag y→x=y) := by
  constructor
  · intro x hx
    obtain ⟨digits,_,level,internal,hw,ha,valid,code⟩ :=
      shape.texOriginalNodeCoordinates [] 0 x hx
    have height : 0+digits.length≤H := by omega
    have bound := texClockMixedRowBound arity rows H recurrence digits 0 0 height root valid
    rw [←code,←level] at bound
    exact ⟨internal,bound,hw,ha⟩
  · intro x hx y hy eq
    obtain ⟨a,pa,la,_,_,_,va,ca⟩ := shape.texOriginalNodeCoordinates [] 0 x hx
    obtain ⟨b,pb,lb,_,_,_,vb,cb⟩ := shape.texOriginalNodeCoordinates [] 0 y hy
    have levels : x.level=y.level := congrArg Sigma.fst eq
    have codes : x.row=y.row := congrArg (fun v : Σ _ : Nat,Nat=>v.2) eq
    have len : a.length=b.length := by omega
    have codeEq : texClockMixedRow arity 0 0 a=texClockMixedRow arity 0 0 b := by rw [←ca,←cb,codes]
    have same := (texClockMixedRowInjective arity a b 0 0 0 len va vb codeEq).2
    exact t.texOriginalNodeRowsPathInj [] 0 0 hx hy (by rw [pa,pb,same])

end TwoTapes.Schedule
