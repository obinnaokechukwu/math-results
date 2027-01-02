module
public import Erdos1189.SmallBinProbability
public import Erdos1189.ActualSmallBinProbability
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- A physical bin sample can be chosen with at most one restricting
prime for every sampled codeword. In the free-word case the roster
is its actual singleton; in the bijective case it follows from the
literal restriction relation. -/
theorem small_bin_sample_unique_prime {W Q:Type*} [Fintype W] [DecidableEq W]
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
      (∀ w q q',t q=some w → t q'=some w → q=q') := by
  rcases hcase with ⟨w,hfree⟩|⟨e,he⟩
  · refine ⟨{w},(fun _=>none),(fun _=>∅),⟨w,by simp⟩,?_,?_,?_,?_,?_,?_⟩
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
  · obtain ⟨T,t,R,hT,ht,h0,hR,hF,hA⟩:=
      small_bin_sample S h n hh hn hQ hP hS (Or.inr ⟨e,he⟩)
    refine ⟨T,t,R,hT,ht,h0,hR,hF,hA,?_⟩
    intro z q q' hz hz'
    exact ((he z.val q).mp ((ht q z).mp hz)).symm.trans
      ((he z.val q').mp ((ht q' z).mp hz'))

/-- On every positive-mass draw, at most one small prime in a bin
can match any prescribed sole reservation. This is precisely the
uniqueness used by the earlier greedy tests in (slots). -/
theorem small_bin_sole_match_unique {Code Q:Type*} [Fintype Code] [DecidableEq Code]
    [Fintype Q] {P:Q → ℕ} (t:Q → Option Code) (R:∀ q,Finset (Fin (P q)))
    (S:∀ q,Code → Finset (Fin (P q)))
    (hunique:∀ z q q',t q=some z → t q'=some z → q=q')
    (z:Code × (∀ q,Fin (P q))) (hz:0<smallBinMass t R S z)
    (q q':Q) (a:Fin (P q)) (a':Fin (P q'))
    (ha:a∈R q) (ha':a'∈R q')
    (hm:z.2 q=a) (hm':z.2 q'=a') : q=q' := by
  apply hunique z.1 q q'
  · exact (smallBinMass_symbol_support t R S z hz q).2 (hm.symm ▸ ha)
  · exact (smallBinMass_symbol_support t R S z hz q').2 (hm'.symm ▸ ha')

end Erdos1189
