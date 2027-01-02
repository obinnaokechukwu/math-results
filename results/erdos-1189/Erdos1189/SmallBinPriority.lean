module
public import Erdos1189.SmallBinUniquePrime

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Preserve the actual priority rule: when an unrestricted code
word exists, choose exactly that word and reserve nothing. Otherwise
the genuine unique-prime sample theorem is used. -/
theorem small_bin_sample_uid_priority {W Q:Type*} [Fintype W] [DecidableEq W]
    [Fintype Q] [DecidableEq Q] {P:Q → ℕ} (S:∀ q:Q,W → Finset (Fin (P q)))
    (h n:ℕ) (hh:0<h) (hn:0<n) (hQ:Fintype.card Q=n)
    (hP:∀ q,16*h*n≤P q) (hS:∀ q w,0<(S q w).card)
    (hcase:(∃ w,∀ q,¬(4*h*(S q w).card<P q)) ∨
      ∃ e:W≃Q,∀ w q,(4*h*(S q w).card<P q)↔e w=q) :
    ∃ (T:Finset W) (t:Q → Option (↥T)) (R:∀ q:Q,Finset (Fin (P q))),
      T.Nonempty ∧
      (∀ q w,t q=some w ↔ 4*h*(S q w.val).card<P q) ∧
      (∀ q,t q=none → R q=∅) ∧
      (∀ q w,t q=some w → Fintype.card (↥T)=n ∧
        R q⊆S q w.val ∧ (R q).card=min 2 (S q w.val).card) ∧
      (∀ q w,2*n≤(S q w.val\R q).card ∨ t q=some w) ∧
      (∀ q w,(reservedAlphabet (t q) (R q) (fun u:↥T=>S q u.val) w).Nonempty) ∧
      (∀ w q q',t q=some w → t q'=some w → q=q') ∧
      ((∃ w,∀ q,¬(4*h*(S q w).card<P q)) → ∀ q,t q=none) := by
  by_cases hprior:∃ w,∀ q,¬(4*h*(S q w).card<P q)
  · obtain ⟨w,hfree⟩:=hprior
    refine ⟨{w},(fun _=>none),(fun _=>∅),⟨w,by simp⟩,?_,?_,?_,?_,?_,?_,fun _ _=>rfl⟩
    · intro q u
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      simp [hu,hfree q]
    · simp
    · simp
    · intro q u
      left
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      apply reserve_unrestricted_capacity _ _ hh hn (hP q)
      · rw [hu]
        exact Nat.le_of_not_gt (hfree q)
      · simp
    · intro q u
      have hu:u.val=w:=Finset.mem_singleton.mp u.property
      simpa [reservedAlphabet,hu] using Finset.card_pos.mp (hS q w)
    · simp
  · obtain ⟨T,t,R,hT,ht,h0,hR,hF,hA,hunique⟩:=
      small_bin_sample_unique_prime S h n hh hn hQ hP hS hcase
    exact ⟨T,t,R,hT,ht,h0,hR,hF,hA,hunique,fun h=>False.elim (hprior h)⟩

end Erdos1189
