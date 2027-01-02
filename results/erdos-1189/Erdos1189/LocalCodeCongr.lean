module
public import Erdos1189.ActualEarlierChoice
public import Erdos1189.TestCandidateCongr

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- Actual active prime alphabet depends only on its own bin's
chosen codeword, not any sampled small codeword. -/
theorem availableAfterActive_code_congr {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (code code':∀ j,ActualBinCodeword p R a j) (i:Fin b) (y:Fin (t i))
    (q:ConstructionPrime I Q) (he:code q.1=code' q.1) :
    availableAfterActive p R a code i y q=availableAfterActive p R a code' i y q := by
  unfold availableAfterActive
  rw [he]

theorem chosenRestrictedPrime_code_congr {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}
    [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (code code':∀ j,ActualBinCodeword p R a j) (i:I) (he:code i=code' i) :
    chosenRestrictedPrime p R a code i=chosenRestrictedPrime p R a code' i := by
  unfold chosenRestrictedPrime
  rw [he]

end Erdos1189
