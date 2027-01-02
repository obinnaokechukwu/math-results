module
public import Erdos1189.InactiveRootEscape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual code survivor count is at least d_p when all physical
code-prime blocks together have at most p-d_p rows. -/
theorem actual_code_survivors_ge {I:Type*} [DecidableEq I] {Q:I → Type*}
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (i:I) (q:Q i) (z:ActualBinCodeword p R a i) (d:ℕ)
    (hd:d≤p i q) (hc:(∑ v,c i q v)≤p i q-d) :
    d≤(actualCodeSurvivors p R a i q z).card := by
  let B:=codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i q
  let av:=fun r v=>a r (.code i v)
  let aq:=fun r=>a r (.prime i q)
  let zv:=fun v=>(z v).val
  have he:(codeExcluded R B av aq zv).card≤∑ v,c i q v:=
    (codeExcluded_card_le R B av aq zv).trans
      (Finset.sum_le_sum (fun v _=>
        (Finset.card_le_card (codeApplicable_subset R B av zv v)).trans
          (le_of_eq (codePrimeBlock_card i q v))))
  have hsum:=codeSurvivors_card_add R B av aq zv
  change (codeSurvivors R B av aq zv).card+(codeExcluded R B av aq zv).card=p i q at hsum
  change d≤(codeSurvivors R B av aq zv).card
  omega

/-- The real reciprocal alphabet weights for large primes. Restricted
large primes cost at most 2/D, and each bin has at most one of them;
every other weight is bounded by 8h/p. -/
theorem large_alphabet_weight_bound {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {b:ℕ} (large:Fin b ↪ I) (h D:ℕ) (hD:0<D)
    (p:∀ a,Q a → ℕ) (L:(Σ a:I,Q a) → ℕ)
    (hp:∀ q:(Σ a:I,Q a),0<p q.1 q.2)
    (hL:∀ q∈allLargePrimes large,D≤L q)
    (hunique:∀ a,∀ q q':Q a,
      4*h*L ⟨a,q⟩<p a q → 4*h*L ⟨a,q'⟩<p a q' → q=q') :
    let ω:=fun q:(Σ a:I,Q a)=>2/(L q:ℝ)
    (∀ q∈allLargePrimes large,ω q≤2/(D:ℝ)) ∧
    (∑ q∈allLargePrimes large,ω q)≤
      2*(b:ℝ)/(D:ℝ)+8*(h:ℝ)*(∑ q:(Σ a:I,Q a),1/(p q.1 q.2:ℝ)) := by
  let F:Finset (Σ a:I,Q a):=allLargePrimes large
  let A:=F.filter (fun q=>4*h*L q<p q.1 q.2)
  let ω:=fun q:(Σ a:I,Q a)=>2/(L q:ℝ)
  have hAr:A.card≤b := by
    have hmap:A.image (fun q:(Σ a:I,Q a)=>q.1)⊆Finset.univ.image large := by
      intro i hi
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hi
      have hqF: q∈F:=(Finset.mem_filter.mp hq).1
      have ⟨j,hj⟩:∃ j:Fin b,large j=q.1:=(Finset.mem_filter.mp hqF).2
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    have hi: Set.InjOn (fun q:(Σ a:I,Q a)=>q.1) (↑A:Set (Σ a:I,Q a)) := by
      intro q hq q' hq' he
      obtain ⟨a,i⟩:=q
      obtain ⟨a',i'⟩:=q'
      dsimp at he
      subst a'
      have hi:=hunique a i i' (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hq').2
      subst i'
      rfl
    have hc:=Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hi,Finset.card_image_of_injective _ large.injective,
      Finset.card_univ,Fintype.card_fin] at hc
    exact hc
  have hpD:0<(D:ℝ):=by exact_mod_cast hD
  have hpoint:∀ q∈F,ω q≤2/(D:ℝ) := by
    intro q hq
    unfold ω
    have hDr:(D:ℝ)≤(L q:ℝ):=by exact_mod_cast hL q hq
    exact div_le_div_of_nonneg_left (by norm_num) hpD hDr
  refine ⟨hpoint,?_⟩
  have hrow (q:Σ a:I,Q a) (hq:q∈F):ω q≤
      8*(h:ℝ)/(p q.1 q.2:ℝ)+(if q∈A then 2/(D:ℝ) else 0) := by
    by_cases hr:q∈A
    · rw [ite_eq_left hr]
      have hn:0≤8*(h:ℝ)/(p q.1 q.2:ℝ):=by positivity
      exact (hpoint q hq).trans (le_add_of_nonneg_left hn)
    · rw [ite_eq_right hr,add_zero]
      have hnr:p q.1 q.2≤4*h*L q :=
        Nat.le_of_not_gt (fun hn=>hr (Finset.mem_filter.mpr ⟨hq,hn⟩))
      have hpR:0<(p q.1 q.2:ℝ):=by exact_mod_cast hp q
      have hLr:0<(L q:ℝ):=hpD.trans_le (by exact_mod_cast hL q hq)
      have hb:(p q.1 q.2:ℝ)≤4*(h:ℝ)*(L q:ℝ):=by exact_mod_cast hnr
      unfold ω
      apply (div_le_div_iff₀ hLr hpR).2
      nlinarith
  calc
    _ ≤ ∑ q∈F,(8*(h:ℝ)/(p q.1 q.2:ℝ)+(if q∈A then 2/(D:ℝ) else 0)) :=
      Finset.sum_le_sum hrow
    _ = (∑ q∈F,8*(h:ℝ)/(p q.1 q.2:ℝ))+(A.card:ℝ)*(2/(D:ℝ)) := by
      rw [Finset.sum_add_distrib]
      have he:F.filter (fun q=>q∈A)=A:=by
        ext q
        simp [A]
      rw [←Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hs:(∑ q∈F,8*(h:ℝ)/(p q.1 q.2:ℝ))≤
          8*(h:ℝ)*(∑ q:Σ a:I,Q a,1/(p q.1 q.2:ℝ)) := by
        calc
          _ ≤ ∑ q:Σ a:I,Q a,8*(h:ℝ)/(p q.1 q.2:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by positivity)
          _ = _ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro q _;ring
      have hAr':(A.card:ℝ)≤(b:ℝ):=by exact_mod_cast hAr
      have hb:=mul_le_mul_of_nonneg_right hAr' (by positivity:0≤2/(D:ℝ))
      calc
        _ ≤ 8*(h:ℝ)*(∑ q:Σ a:I,Q a,1/(p q.1 q.2:ℝ))+(b:ℝ)*(2/(D:ℝ)) := add_le_add hs hb
        _ = _ := by ring

end Erdos1189
