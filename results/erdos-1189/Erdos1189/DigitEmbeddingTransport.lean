module
public import Erdos1189.DigitModel
public import Mathlib.Data.Finset.Image

@[expose] public section
namespace Erdos1189

variable {ι κ ρ σ:Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ρ] [DecidableEq σ] {p:ι→ℕ} {q:κ→ℕ}

def pullDigitWord (e:ι↪κ) (h:∀ i,q (e i)=p i) (w:Word q) : Word p :=
  fun i=>Fin.cast (h i) (w (e i))

noncomputable def pushDigitWord (e:ι↪κ) (h:∀ i,q (e i)=p i)
    (hq:∀ k,2≤q k) (w:Word p) : Word q := by
  classical
  exact fun k=>if he:∃ i,e i=k then
    Fin.cast ((h (Classical.choose he)).symm.trans
      (congrArg q (Classical.choose_spec he))) (w (Classical.choose he))
    else zeroWord q hq k

omit [DecidableEq ι] [DecidableEq κ] in
theorem pull_push_digitWord (e:ι↪κ) (h:∀ i,q (e i)=p i)
    (hq:∀ k,2≤q k) (w:Word p) :
    pullDigitWord e h (pushDigitWord e h hq w)=w := by
  classical
  funext i
  unfold pullDigitWord pushDigitWord
  let he:∃ a,e a=e i:=⟨i,rfl⟩
  rw [dite_eq_left he]
  have hchosen:Classical.choose he=i:=e.injective (Classical.choose_spec he)
  apply Fin.ext
  simpa only [Fin.val_cast] using congrArg (fun a:ι=>(w a).val) hchosen

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq σ] in
/-- Exact equality tests on an embedded support, including arbitrary
new assignments to the enlarged alphabet. -/
theorem embedded_row_hits (e:ι↪κ) (h:∀ i,q (e i)=p i)
    (f:ρ↪σ) (s:ρ→Finset ι) (t:σ→Finset κ)
    (r:ρ) (hr:t (f r)=(s r).map e) (a:σ→Word q) (w:Word q) :
    RowHits t a (f r) w ↔
      RowHits s (fun r=>pullDigitWord e h (a (f r))) r (pullDigitWord e h w) := by
  constructor
  · intro hh i hi
    have hi':e i∈t (f r):=hr.symm ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
    exact congrArg (Fin.cast (h i)) (hh _ hi')
  · intro hh k hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp (hr ▸ hk)
    have he:=congrArg Fin.val (hh i hi)
    exact Fin.ext he

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq σ] in
/-- The image of the same labelled rows is coverable exactly when
the original rows are. Unused ambient digits have no effect. -/
theorem rowCoverable_embedding_iff (e:ι↪κ) (h:∀ i,q (e i)=p i)
    (hq:∀ k,2≤q k) (f:ρ↪σ) (s:ρ→Finset ι) (t:σ→Finset κ)
    (R:Finset ρ) (hr:∀ r∈R,t (f r)=(s r).map e) :
    RowCoverable p s R ↔ RowCoverable q t (R.map f) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    let A:σ→Word q:=fun r=>if he:∃ x,f x=r then
      pushDigitWord e h hq (a (Classical.choose he)) else zeroWord q hq
    have hA (r:ρ):A (f r)=pushDigitWord e h hq (a r):=by
      let he:∃ x,f x=f r:=⟨r,rfl⟩
      unfold A
      rw [dite_eq_left he]
      rw [f.injective (Classical.choose_spec he)]
    refine ⟨A,fun w=>?_⟩
    obtain ⟨r,hrR,hh⟩:=ha (pullDigitWord e h w)
    refine ⟨f r,Finset.mem_map.mpr ⟨r,hrR,rfl⟩,
      (embedded_row_hits e h f s t r (hr r hrR) A w).mpr ?_⟩
    intro i hi
    simpa only [hA,pull_push_digitWord] using hh i hi
  · rintro ⟨A,hA⟩
    refine ⟨fun r=>pullDigitWord e h (A (f r)),fun w=>?_⟩
    obtain ⟨r,hrR,hh⟩:=hA (pushDigitWord e h hq w)
    obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hrR
    subst r
    refine ⟨a,ha,?_⟩
    have hhit:=(embedded_row_hits e h f s t a (hr a ha) A _).mp hh
    simpa only [pull_push_digitWord] using hhit

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] in
/-- Exact irreducibility transport, allowing all possible reassignments
and all proper subsets of the literal image of the original rows. -/
theorem rowIrreducible_embedding (e:ι↪κ) (h:∀ i,q (e i)=p i)
    (hq:∀ k,2≤q k) (f:ρ↪σ) (s:ρ→Finset ι) (t:σ→Finset κ)
    (R:Finset ρ) (hr:∀ r∈R,t (f r)=(s r).map e)
    (hI:RowIrreducible p s R) :
    RowIrreducible q t (R.map f) := by
  classical
  refine ⟨(rowCoverable_embedding_iff e h hq f s t R hr).mp hI.1,?_⟩
  intro T hT hCov
  let U:=R.filter (fun r=>f r∈T)
  have hU:U⊆R:=Finset.filter_subset _ _
  have hEq:U.map f=T:=by
    ext r
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro h
      obtain ⟨a,ha,he⟩:=Finset.mem_map.mp ((Finset.ssubset_iff_subset_ne.mp hT).1 h)
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm ▸ h⟩,he⟩
  have hproper:U⊂R:=Finset.ssubset_iff_subset_ne.mpr ⟨hU,fun he=>by rw [he] at hEq; exact (Finset.ssubset_iff_subset_ne.mp hT).2 hEq.symm⟩
  apply hI.2 U hproper
  apply (rowCoverable_embedding_iff e h hq f s t U (fun r hrU=>hr r (hU hrU))).mpr
  simpa only [hEq] using hCov

end Erdos1189
