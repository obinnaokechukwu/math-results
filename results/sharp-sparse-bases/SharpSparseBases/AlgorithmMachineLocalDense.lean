module
public import SharpSparseBases.AlgorithmMachineLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalDense

def keys : List ℕ → List (List ℕ)
  | [] => [[]]
  | n::ns => (List.range n).flatMap fun j => (keys ns).map (j::·)

def address : List ℕ → List ℕ → ℕ
  | _::ns,x::xs => x * ns.prod + address ns xs
  | _,_ => 0

def Valid : List ℕ → List ℕ → Prop
  | [],[] => True
  | n::ns,x::xs => x<n ∧ Valid ns xs
  | _,_ => False

theorem keys_length (ns:List ℕ) : (keys ns).length=ns.prod := by
  induction ns with
  | nil=>rfl
  | cons n ns ih=>simp [keys,List.length_flatMap,ih]

theorem block_lookup {α β : Type} (xs:List α) (f:α→List β) (D j k:ℕ) (x:α)
    (hf:∀z,(f z).length=D) (hj:xs[j]?=some x) (hk:k<D):
    (xs.flatMap f)[j*D+k]?=(f x)[k]? := by
  induction xs generalizing j with
  | nil=>simp at hj
  | cons y ys ih=>
    cases j with
    | zero=>
      simp at hj
      subst x
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left]
      rw [hf]; exact hk
    | succ j=>
      simp only [List.getElem?_cons_succ] at hj
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right]
      · rw [hf,show (j+1)*D+k-D=j*D+k by rw [Nat.add_mul,Nat.one_mul];omega]
        exact ih j hj
      · rw [hf,Nat.add_mul,Nat.one_mul];omega

theorem address_lt (ns xs:List ℕ) (h:Valid ns xs):address ns xs<ns.prod := by
  induction ns generalizing xs with
  | nil=>cases xs <;> simp_all [Valid,address]
  | cons n ns ih=>
    cases xs with
    | nil=>simp [Valid] at h
    | cons x xs=>
      obtain ⟨hx,hxs⟩:=h
      have ht:=ih xs hxs
      have hm:=Nat.mul_le_mul_right ns.prod (show x+1≤n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      simp only [address,List.prod_cons]
      omega

theorem keys_at (ns xs:List ℕ) (h:Valid ns xs):(keys ns)[address ns xs]?=some xs := by
  induction ns generalizing xs with
  | nil=>cases xs <;> simp_all [Valid,address,keys]
  | cons n ns ih=>
    cases xs with
    | nil=>simp [Valid] at h
    | cons x xs=>
      obtain ⟨hx,hxs⟩:=h
      have ht:=address_lt ns xs hxs
      simp only [keys,address]
      rw [block_lookup (List.range n) (fun j=>(keys ns).map (j::·)) ns.prod x (address ns xs) x]
      · simp [List.getElem?_map,ih xs hxs]
      · intro z; simp [keys_length]
      · simp [hx]
      · exact ht

def table (P:List ℕ→Bool) (ns:List ℕ):List Bool:=(keys ns).map P

theorem table_at (P:List ℕ→Bool) (ns xs:List ℕ) (h:Valid ns xs):
    (table P ns)[address ns xs]?=some (P xs) := by
  simp [table,List.getElem?_map,keys_at ns xs h]

theorem indexed_split {α:Type} (ys:List α) (i:ℕ) (x:α) (h:ys[i]?=some x):
    ∃ pre suf, pre.length=i ∧ ys=pre++[x]++suf := by
  induction ys generalizing i with
  | nil=>simp at h
  | cons y ys ih=>
    cases i with
    | zero=>
      simp at h
      subst y
      exact ⟨[],ys,rfl,rfl⟩
    | succ i=>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre,suf,hlen,hs⟩:=ih i h
      refine ⟨y::pre,suf,by simp [hlen],?_⟩
      rw [hs]
      rfl

open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)

theorem actual_membership (P:List ℕ→Bool) (ns xs:List ℕ) (h:Valid ns xs):
    Ticks (TM2.step RowLookup.machine) (2*address ns xs+8)
      (RowLookup.cfg (some .seek) none (table P ns) (RowLookup.tokens (address ns xs))
        (RowLookup.tokens 1) [] [] [])
      (RowLookup.cfg none none (table P ns) [] [] [] [] [P xs]) := by
  obtain ⟨pre,suf,hlen,hs⟩:=indexed_split (table P ns) (address ns xs) (P xs) (table_at P ns xs h)
  have ht:=RowLookup.lookup_run pre [P xs] suf
  rw [←hlen,hs]
  simpa only [List.length_singleton] using ht

end SharpSparseBases.Algorithm.Binary.LocalDense
