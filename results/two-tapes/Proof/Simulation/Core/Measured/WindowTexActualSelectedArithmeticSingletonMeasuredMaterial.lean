module
public import WindowTexActualSelectedArithmeticOrdinaryMeasuredMaterial
public import WindowTexActualSelectedArithmeticSmallMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texSelectedSmallJoinRun {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (j t : Nat) :
    run T c (j+t)=run T (run T c j) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step T) ih

/-- True singleton branch after q0. The physical long high on A1+1
selects one or two writes; the two read-only class rows are charged
before those actual writes. The selected writer's raw words and
whole-word echoes are exposed at every paid prefix. -/
theorem texActualSelectedArithmeticSingletonMeasured {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=0)
    (singleton : shortHi (c.tapeA c.headA)=true)
    (u : Nat) (small : u=1 ∨ u=2)
    (classMark : longHi (c.tapeA (c.headA+1))=decide (u=1))
    (ownsA ownsB arithB : Int→Prop)
    (homeA : ownsA c.headA) (nextA : ownsA (c.headA+1))
    (bGrant : ∀ i<u,ownsB (texSelectedArithReverseAddress c.headB i) ∧
      arithB (texSelectedArithReverseAddress c.headB i)) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    TexSelectedArithmeticMeasuredRun (run T c) c putWord u (2+u) ownsA ownsB := by
  intro T
  let R:=run T c
  have up : 0<u := by rcases small with h|h <;> omega
  have highEq : texSelectedArithReverseAddress c.headB 0=c.headB := by
    change c.headB-0=c.headB
    exact Int.sub_zero _
  have lowEq : texSelectedArithReverseAddress c.headB 1=c.headB-1 := rfl
  have highLease : ownsB c.headB ∧ arithB c.headB := by rw [←highEq]; exact bGrant 0 up
  obtain ⟨one,two,classVisits,classHeld⟩ := texActualSelectedArithmeticSingletonClass
    shortHi longHi widthLo widthHi putWord c start singleton ownsA ownsB homeA nextA highLease.1
  change R 1=⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB⟩ at one
  change R 2=⟨if longHi (c.tapeA (c.headA+1)) then 4 else 5,c.tapeA,c.tapeB,c.headA,c.headB⟩ at two
  let mid:=R 2
  have midA : mid.headA=c.headA := congrArg (fun x=>x.headA) two
  have midB : mid.headB=c.headB := congrArg (fun x=>x.headB) two
  have midTapeA : mid.tapeA=c.tapeA := congrArg (fun x=>x.tapeA) two
  have midTapeB : mid.tapeB=c.tapeB := congrArg (fun x=>x.tapeB) two
  have tail (t : Nat) : R (2+t)=run T mid t := texSelectedSmallJoinRun T c 2 t
  have firstThree (t : Nat) (ht : t≤2) : (R t).state≠7 := by
    have casesT : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases casesT with h|h|h
    · subst t
      change c.state≠7
      rw [start]
      decide
    · subst t
      rw [one]
      change (1:Fin 8)≠7
      decide
    · subst t
      rw [two]
      change (if longHi (c.tapeA (c.headA+1)) then (4:Fin 8) else 5)≠7
      split
      · decide
      · decide
  change TexSelectedArithmeticMeasuredRun R c putWord u (2+u) ownsA ownsB
  rcases small with u1|u2
  · have selected : mid.state=4 := by
      have h := congrArg (fun x=>x.state) two
      change mid.state=(if longHi (c.tapeA (c.headA+1)) then 4 else 5) at h
      have mark : longHi (c.tapeA (c.headA+1))=true := classMark.trans (congrArg (fun n=>decide (n=1)) u1)
      rw [ite_eq_left mark] at h
      exact h
    have mh : ownsA mid.headA := by rw [midA]; exact homeA
    have ml : ownsB mid.headB ∧ arithB mid.headB := by rw [midB]; exact highLease
    obtain ⟨finish,_,_⟩ := texActualSelectedArithmeticOneCell
      shortHi longHi widthLo widthHi putWord mid selected ownsA ownsB arithB mh ml
    let ww:=putWord (c.tapeB c.headB) true true
    have three : R 3=⟨7,c.tapeA,overwrite c.tapeB c.headB ww,c.headA,c.headB⟩ := by
      calc
        R 3=run T mid 1 := tail 1
        _=⟨7,mid.tapeA,overwrite mid.tapeB mid.headB
          (putWord (mid.tapeB mid.headB) true true),mid.headA,mid.headB⟩ := finish
        _=_ := by rw [midA,midB,midTapeA,midTapeB]
    have bill : 2+u=3 := by omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      exact firstThree t (by omega)
    · rw [bill,three]
    · rw [bill,three]
    · rw [bill,three,u1]
      exact highEq.symm
    · intro t ht
      by_cases early : t≤2
      · exact (classHeld t early).1
      · have eq : t=3 := by omega
        rw [eq,three]
    · intro i hi
      have eq : i=0 := by omega
      subst i
      rw [bill,three,highEq]
      change overwrite c.tapeB c.headB ww c.headB=putWord (c.tapeB c.headB) (decide (0+1=u)) (decide (0=0))
      rw [u1]
      exact ite_eq_left rfl
    · intro t ht z off
      by_cases early : t≤2
      · exact congrFun (classHeld t early).2 z
      · have eq : t=3 := by omega
        rw [eq,three]
        exact ite_eq_right (fun hit=>off 0 up (hit.trans highEq.symm))
    · intro t ht
      by_cases early : t≤2
      · exact classVisits t early
      · have eq : t=3 := by omega
        rw [eq,three]
        exact ⟨homeA,highLease.1⟩
    · intro t ht z
      by_cases early : t≤2
      · exact Or.inl (congrFun (classHeld t early).2 z)
      · have eq : t=3 := by omega
        rw [eq,three]
        by_cases hit : z=c.headB
        · right
          refine ⟨0,up,hit.trans highEq.symm,?_⟩
          subst z
          rw [u1]
          exact ite_eq_left rfl
        · exact Or.inl (ite_eq_right hit)
  · have selected : mid.state=5 := by
      have h := congrArg (fun x=>x.state) two
      change mid.state=(if longHi (c.tapeA (c.headA+1)) then 4 else 5) at h
      have mark : longHi (c.tapeA (c.headA+1))=false := classMark.trans (congrArg (fun n=>decide (n=1)) u2)
      rw [ite_eq_right (by rw [mark]; decide)] at h
      exact h
    have mh : ownsA mid.headA := by rw [midA]; exact homeA
    have ml : ownsB mid.headB ∧ arithB mid.headB := by rw [midB]; exact highLease
    have lowLease : ownsB (c.headB-1) ∧ arithB (c.headB-1) := by
      rw [←lowEq]; exact bGrant 1 (by omega)
    have ml2 : ownsB (mid.headB-1) ∧ arithB (mid.headB-1) := by rw [midB]; exact lowLease
    obtain ⟨firstWrite,lastWrite,_,_,_⟩ := texActualSelectedArithmeticTwoCells
      shortHi longHi widthLo widthHi putWord mid selected ownsA ownsB arithB mh ml ml2
    let high:=c.headB
    let low:=c.headB-1
    let hiWord:=putWord (c.tapeB high) false true
    let loWord:=putWord (c.tapeB low) true false
    have three : R 3=⟨6,c.tapeA,overwrite c.tapeB high hiWord,c.headA,low⟩ := by
      calc
        R 3=run T mid 1 := tail 1
        _=⟨6,mid.tapeA,overwrite mid.tapeB mid.headB
          (putWord (mid.tapeB mid.headB) false true),mid.headA,mid.headB-1⟩ := firstWrite
        _=_ := by rw [midA,midB,midTapeA,midTapeB]
    have four : R 4=⟨7,c.tapeA,overwrite (overwrite c.tapeB high hiWord) low loWord,c.headA,low⟩ := by
      calc
        R 4=run T mid 2 := tail 2
        _=⟨7,mid.tapeA,overwrite (overwrite mid.tapeB mid.headB
          (putWord (mid.tapeB mid.headB) false true)) (mid.headB-1)
          (putWord (mid.tapeB (mid.headB-1)) true false),mid.headA,mid.headB-1⟩ := lastWrite
        _=_ := by rw [midA,midB,midTapeA,midTapeB]
    have sep : low≠high := by unfold low high; omega
    have bill : 2+u=4 := by omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      by_cases early : t≤2
      · exact firstThree t early
      · have eq : t=3 := by omega
        rw [eq,three]
        change (6:Fin 8)≠7
        decide
    · rw [bill,four]
    · rw [bill,four]
    · rw [bill,four,u2]
      exact lowEq.symm
    · intro t ht
      by_cases early : t≤2
      · exact (classHeld t early).1
      · have casesT : t=3 ∨ t=4 := by omega
        rcases casesT with h|h
        · rw [h,three]
        · rw [h,four]
    · intro i hi
      have casesI : i=0 ∨ i=1 := by omega
      rcases casesI with h|h
      · subst i
        rw [bill,four,highEq,u2]
        change overwrite (overwrite c.tapeB high hiWord) low loWord high=hiWord
        simp only [overwrite,ite_eq_right (Ne.symm sep),ite_true]
      · subst i
        rw [bill,four,lowEq,u2]
        change overwrite (overwrite c.tapeB high hiWord) low loWord low=loWord
        exact ite_eq_left rfl
    · intro t ht z off
      by_cases early : t≤2
      · exact congrFun (classHeld t early).2 z
      · have highOff : z≠high := fun hit=>off 0 up (hit.trans highEq.symm)
        have lowOff : z≠low := fun hit=>off 1 (by omega) (hit.trans lowEq.symm)
        have casesT : t=3 ∨ t=4 := by omega
        rcases casesT with h|h
        · rw [h,three]
          exact ite_eq_right highOff
        · rw [h,four]
          change overwrite (overwrite c.tapeB high hiWord) low loWord z=c.tapeB z
          simp only [overwrite,ite_eq_right highOff,ite_eq_right lowOff]
    · intro t ht
      by_cases early : t≤2
      · exact classVisits t early
      · have casesT : t=3 ∨ t=4 := by omega
        rcases casesT with h|h
        · rw [h,three]
          exact ⟨homeA,lowLease.1⟩
        · rw [h,four]
          exact ⟨homeA,lowLease.1⟩
    · intro t ht z
      by_cases early : t≤2
      · exact Or.inl (congrFun (classHeld t early).2 z)
      · have casesT : t=3 ∨ t=4 := by omega
        rcases casesT with h|h
        · rw [h,three]
          by_cases hit : z=high
          · right
            refine ⟨0,up,hit.trans highEq.symm,?_⟩
            subst z
            rw [u2]
            exact ite_eq_left rfl
          · exact Or.inl (ite_eq_right hit)
        · rw [h,four]
          by_cases hit : z=low
          · right
            refine ⟨1,by omega,hit.trans lowEq.symm,?_⟩
            subst z
            rw [u2]
            exact ite_eq_left rfl
          · by_cases hitHigh : z=high
            · right
              refine ⟨0,up,hitHigh.trans highEq.symm,?_⟩
              subst z
              rw [u2]
              change overwrite (overwrite c.tapeB high hiWord) low loWord high=hiWord
              simp only [overwrite,ite_eq_right (Ne.symm sep),ite_true]
            · left
              change overwrite (overwrite c.tapeB high hiWord) low loWord z=c.tapeB z
              simp only [overwrite,ite_eq_right hitHigh,ite_eq_right hit]

end TwoTapes.Physical.Preparation
