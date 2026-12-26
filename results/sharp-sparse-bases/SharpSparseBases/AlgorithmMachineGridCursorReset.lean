module
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
def FalseBanks {K:ℕ} (L: Banks K):Prop:=∀j x,x∈L j→x=false
theorem false_update {K:ℕ} (L:Banks K) (i:Fin K) (v:List Bool)
    (h:FalseBanks L) (hv:∀x,x∈v→x=false):FalseBanks (Function.update L i v):=by
  intro j x hx
  by_cases e:j=i
  · subst j;rw [Function.update_self] at hx;exact hv x hx
  · rw [Function.update_of_ne e] at hx;exact h j x hx
theorem advanceFrom_false {K:ℕ} (i:Fin K) (L H:Banks K)
    (hL:FalseBanks L) (hH:FalseBanks H):
    FalseBanks (advanceFrom i L H).2.1 ∧ FalseBanks (advanceFrom i L H).2.2:=by
  rw [advanceFrom]
  split
  · rename_i x xs e
    constructor
    · apply false_update L i _ hL
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|hz
      · apply hH i;rw [e];simp
      · exact hL i z hz
    · apply false_update H i _ hH
      intro z hz;apply hH i;rw [e];simp [hz]
  · have hL':FalseBanks (Function.update L i []):=false_update L i [] hL (by simp)
    have hH':FalseBanks (Function.update H i (L i).reverse):=false_update H i _ hH (by simpa [FalseBanks] using hL i)
    split
    · exact advanceFrom_false _ _ _ hL' hH'
    · exact ⟨hL',hH'⟩
termination_by K-i.val
decreasing_by omega

theorem iterate_false {K:ℕ} (r:Fin K→ℕ) (i:ℕ):
    FalseBanks (iterate (initialState r) i).1 ∧ FalseBanks (iterate (initialState r) i).2:=by
  induction i with
  | zero=>
    constructor
    · simp [FalseBanks,iterate,initialState]
    · intro j x hx;have hh:=List.mem_replicate.mp hx;exact hh.2
  | succ i ih=>
    by_cases h:0<K
    · simpa only [iterate,next,advance,dite_eq_left h] using
        advanceFrom_false ⟨0,h⟩ _ _ ih.1 ih.2
    · simpa only [iterate,next,advance,dite_eq_right h] using ih

theorem false_eq_replicate (v:List Bool) (h:∀x,x∈v→x=false):v=List.replicate v.length false:=by
  induction v with
  | nil=>rfl
  | cons x xs ih=>
    have hx:x=false:=h x (by simp)
    have hh:=ih (by intro z hz;exact h z (by simp [hz]))
    rw [hx,List.length_cons,List.replicate_succ,←hh]

theorem iterate_reset {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (hc:0<capacity (initialState r)):
    iterate (initialState r) (capacity (initialState r))=initialState r:=by
  let n:=capacity (initialState r)
  have hn:n-1<n:=by omega
  have he:n-1+1=n:=by omega
  have hO:overflow (iterate (initialState r) (n-1))=true:=by
    rw [iterate_overflow r _ hn]
    change decide (n-1+1=n)=true
    simp [he]
  have hRank:=((next_rank (iterate (initialState r) (n-1))).1 hO).1
  rw [←iterate] at hRank
  change rank (iterate (initialState r) (n-1+1))=0 at hRank
  rw [he] at hRank
  have hrank:rank (iterate (initialState r) n)=rank (initialState r):=by rw [hRank,initial_rank]
  have hl (j:Fin K):((iterate (initialState r) n).1 j).length=0:=
    rank_digits _ _ (iterate_radix _ _) hrank j
  have hhigh (j:Fin K):((iterate (initialState r) n).2 j).length=r j-1:=by
    have hh:=iterate_radix (initialState r) n j
    rw [initial_radix r hr] at hh
    unfold radix at hh
    have h:=hl j
    omega
  have hf:=iterate_false r n
  apply Prod.ext <;> funext j
  · exact List.length_eq_zero_iff.mp (hl j)
  · rw [false_eq_replicate _ (hf.2 j),hhigh]
    rfl
end SharpSparseBases.Algorithm.Binary.LocalOdometer
