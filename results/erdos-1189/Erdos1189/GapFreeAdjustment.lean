module
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Every subsequent optional row block has cost at most one beyond
the whole interval of sums already available. Equal costs are allowed;
the optional labels themselves are retained. -/
def gapFreeFrom {ρ:Type*} (w:ρ→ℕ) : ℕ→List ρ→Prop
  | _,[]=>True
  | U,r::L=>w r≤U+1 ∧ gapFreeFrom w (U+w r) L

/-- If the old choices realize every cost through U, adjoining an
ordered list of genuinely selectable blocks gives every cost through
U plus their sum. The result returns the selected original sublist. -/
theorem gapFree_select {ρ:Type*} (w:ρ→ℕ) (L:List ρ) (U:ℕ)
    (h:gapFreeFrom w U L) (k:ℕ) (hk:k≤U+(L.map w).sum) :
    ∃ b≤U,∃ M:List ρ,M.Sublist L ∧ b+(M.map w).sum=k := by
  induction L generalizing U k with
  | nil =>
    refine ⟨k,by simpa using hk,[],List.Sublist.slnil,?_⟩
    simp
  | cons r L ih =>
    obtain ⟨hr,hL⟩:=h
    have hk':k≤(U+w r)+(L.map w).sum:=by
      simpa only [List.map_cons,List.sum_cons,←Nat.add_assoc] using hk
    obtain ⟨b,hb,M,hM,hkM⟩:=ih (U+w r) hL k hk'
    by_cases hbu:b≤U
    · exact ⟨b,hbu,M,hM.cons r,hkM⟩
    · refine ⟨b-w r,by omega,r::M,hM.cons_cons r,?_⟩
      simp only [List.map_cons,List.sum_cons]
      omega

/-- No initial choices are needed when the first J binary extras
themselves supply the interval through J. -/
theorem gapFree_select_zero {ρ:Type*} (w:ρ→ℕ) (L:List ρ)
    (h:gapFreeFrom w 0 L) (k:ℕ) (hk:k≤(L.map w).sum) :
    ∃ M:List ρ,M.Sublist L ∧ (M.map w).sum=k := by
  obtain ⟨b,hb,M,hM,he⟩:=gapFree_select w L 0 h k (by simpa using hk)
  have hb0:b=0:=by omega
  exact ⟨M,hM,by simpa [hb0] using he⟩

theorem gapFreeFrom_mono {ρ:Type*} (w:ρ→ℕ) (L:List ρ) {U V:ℕ}
    (hUV:U≤V) (h:gapFreeFrom w U L) : gapFreeFrom w V L := by
  induction L generalizing U V with
  | nil => trivial
  | cons r L ih =>
    obtain ⟨hr,hL⟩:=h
    exact ⟨by omega,ih (by omega) hL⟩

/-- A complete later band can be appended if its first cost fits the
current interval and every subsequent cost fits its initial budget.
This suffices when all primes of the band are at most its endpoint. -/
theorem gapFreeFrom_of_bounded {ρ:Type*} (w:ρ→ℕ) (L:List ρ) (U:ℕ)
    (h:∀ r∈L,w r≤U+1) : gapFreeFrom w U L := by
  induction L generalizing U with
  | nil => trivial
  | cons r L ih =>
    refine ⟨h r (by simp),ih (U+w r) ?_⟩
    intro z hz
    have hz':=h z (by simp [hz])
    omega

theorem gapFreeFrom_append {ρ:Type*} (w:ρ→ℕ) (L M:List ρ) (U:ℕ)
    (hL:gapFreeFrom w U L)
    (hM:gapFreeFrom w (U+(L.map w).sum) M) :
    gapFreeFrom w U (L++M) := by
  induction L generalizing U with
  | nil => simpa using hM
  | cons r L ih =>
    obtain ⟨hr,ht⟩:=hL
    exact ⟨hr,ih (U+w r) ht (by simpa only [List.map_cons,List.sum_cons,←Nat.add_assoc] using hM)⟩

/-- Finite signed first crossing. Negative changes are expressly
allowed. The immediately preceding size is below k, and its gap
is bounded by the single positive crossing step. -/
theorem first_size_crossing (s:ℕ→ℕ) (n k B:ℕ)
    (hstart:s 0<k) (hend:k≤s n)
    (hstep:∀ i<n,s (i+1)≤s i+B) :
    ∃ i<n,s i<k ∧ k≤s (i+1) ∧ k-s i≤B := by
  let P (i:ℕ):Prop:=i≤n ∧ k≤s i
  have hP:∃ i,P i:=⟨n,le_rfl,hend⟩
  let j:=Nat.find hP
  have hj:P j:=Nat.find_spec hP
  have hjpos:0<j:=by
    by_contra hn
    have he:j=0:=by omega
    exact (not_le_of_gt hstart) (he ▸ hj.2)
  let i:=j-1
  have hi:i+1=j:=by dsimp [i];omega
  have hin:i<n:=by have hh:=hj.1;omega
  have hbelow:s i<k:=by
    by_contra hn
    have hp:P i:=⟨by omega,by omega⟩
    have hle:j≤i:=Nat.find_min' hP hp
    omega
  have habove:k≤s (i+1):=hi.symm ▸ hj.2
  exact ⟨i,hin,hbelow,habove,by have hh:=hstep i hin;omega⟩

end Erdos1189
