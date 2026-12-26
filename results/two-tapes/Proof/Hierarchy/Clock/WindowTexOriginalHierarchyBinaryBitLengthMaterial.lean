module
public import WindowTexOriginalHierarchyBinaryCounterArithmeticMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The physical counter's increment preserves the canonical
most significant one (the empty word is only the zero counter). -/
theorem texHierarchyBinaryIncrementLastMaterial (word : List Bool)
    (canonical : word=[]∨word.getLast?=some true):
    (texHierarchyBinaryIncrementMaterial word).getLast?=some true :=by
  induction word with
  | nil=>rfl
  | cons b tail ih=>
    cases tail with
    | nil=>cases b <;> rfl
    | cons a rest=>
      have tailLast : (a::rest).getLast?=some true:=by
        rcases canonical with impossible|good
        · cases impossible
        · simpa only [List.getLast?_cons_cons] using good
      cases b with
      | false=>simpa only [texHierarchyBinaryIncrementMaterial,List.getLast?_cons_cons] using tailLast
      | true=>
        have incTail:=ih (Or.inr tailLast)
        simp [texHierarchyBinaryIncrementMaterial,List.getLast?_cons,incTail]

theorem texHierarchyBinaryCountLastMaterial (n : Nat) (positive : 0<n):
    (texHierarchyBinaryCountMaterial n).getLast?=some true :=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [texHierarchyBinaryCountMaterial]
    apply texHierarchyBinaryIncrementLastMaterial
    cases n with
    | zero=>exact Or.inl rfl
    | succ n=>exact Or.inr (ih (Nat.zero_lt_succ _))

theorem texHierarchyBinaryValueUpperMaterial (word : List Bool):
    texHierarchyBinaryValueMaterial word<2^word.length :=by
  induction word with
  | nil=>decide
  | cons b tail ih=>
    cases b <;> simp only [texHierarchyBinaryValueMaterial,List.length_cons,Nat.pow_succ] <;> omega

theorem texHierarchyBinaryValueLowerMaterial (word : List Bool) (canonical : word.getLast?=some true):
    2^(word.length-1)≤texHierarchyBinaryValueMaterial word :=by
  induction word with
  | nil=>simp at canonical
  | cons b tail ih=>
    cases tail with
    | nil=>
      cases b with
      | false=>simp at canonical
      | true=>decide
    | cons a rest=>
      have tailLast : (a::rest).getLast?=some true:=by simpa only [List.getLast?_cons_cons] using canonical
      have lower:=ih tailLast
      have lengthPos : 0<(a::rest).length:=by simp
      have exp : (a::rest).length=((a::rest).length-1)+1:=by omega
      have pow : 2^(a::rest).length=2^((a::rest).length-1)*2:=by
        calc
          _=2^(((a::rest).length-1)+1):=congrArg (fun j : Nat=>2^j) exp
          _=_:=Nat.pow_succ _ _
      have doubled : 2^(a::rest).length≤2*texHierarchyBinaryValueMaterial (a::rest):=by
        rw [pow]
        omega
      cases b with
      | false=>
        change 2^(a::rest).length≤2*texHierarchyBinaryValueMaterial (a::rest)
        exact doubled
      | true=>
        change 2^(a::rest).length≤2*texHierarchyBinaryValueMaterial (a::rest)+1
        omega

/-- The actual positive stored binary count has exactly
1+floor(log2 n) digits, expressed by Lean's integer log2.
The proof uses its canonical high digit and exact numeric value,
not a bound on a different binary representation. -/
theorem texHierarchyBinaryCountBitsMaterial (n : Nat) (positive : 0<n):
    (texHierarchyBinaryCountMaterial n).length=1+n.log2 :=by
  let w:=texHierarchyBinaryCountMaterial n
  have canonical : w.getLast?=some true:=texHierarchyBinaryCountLastMaterial n positive
  have value : texHierarchyBinaryValueMaterial w=n:=texHierarchyBinaryCountValueMaterial n
  have upper:=texHierarchyBinaryValueUpperMaterial w
  have lower:=texHierarchyBinaryValueLowerMaterial w canonical
  rw [value] at upper lower
  have ne : n≠0:=by omega
  have u : n.log2<w.length:=(Nat.log2_lt ne).2 upper
  have l : w.length-1≤n.log2:=(Nat.le_log2 ne).2 lower
  change w.length=1+n.log2
  omega

end TwoTapes.Physical.Preparation
