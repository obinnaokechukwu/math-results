module
public import SharpSparseBases.AlgorithmRationalWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

theorem RationalFits_zero : RationalFits 0 0 := by
  exact ⟨Fraction.zero,by simp [Fraction.value,Fraction.zero],by simp [Fraction.Fits,Fraction.zero]⟩

theorem pairTerm_multiplier {N C b:ℕ} (k:ℕ) (I:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (p:Fin b×Fin b) (q:Fin N×Fin N) :
    RationalFits 1 (pairTerm k I marks p q).multiplier := by
  unfold pairTerm
  change RationalFits 1 (if p.1<p.2 ∧ ¬Disjoint (marks q.1) (marks q.2) then 1 else 0)
  split
  · exact RationalFits_nat 1
  · exact RationalFits_mono (by decide : 0≤1) RationalFits_zero

theorem penaltyTerms_multiplier {b N C:ℕ} (k:ℕ) (I:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈penaltyTerms k I marks) :
    RationalFits 1 t.multiplier := by
  unfold penaltyTerms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨z,rfl⟩:=List.mem_ofFn.mp ht
  exact pairTerm_multiplier _ _ _ _ _

theorem Jterms_multiplier {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Jterms g k I marks) : RationalFits (g+k+1) t.multiplier := by
  unfold Jterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  unfold JrowTerms at ht
  have hgk:=RationalFits_mul (RationalFits_nat g) (RationalFits_nat k)
  rcases List.mem_cons.mp ht with rfl|ht
  · exact RationalFits_mono (by omega) hgk
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact RationalFits_mul (RationalFits_neg hgk) (penaltyTerms_multiplier _ _ _ _ hu)

theorem Kterms_multiplier {b N C R:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Kterms k I marks) : RationalFits 1 t.multiplier := by
  unfold Kterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨y,rfl⟩:=List.mem_ofFn.mp ht
  exact RationalFits_nat 1

def Jmean_width (R N b g k:ℕ):ℕ := R*(1+b*b*N*N)*(g+k+1+b*(N+4)+2)
def Kmean_width (R C N b:ℕ):ℕ := C*R*R*(1+b*(N+4)+2)

theorem Jmean_rational_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) : RationalFits (Jmean_width R N b g k) (Jmean b g k I marks) := by
  have hh:=evalScore_rational_fits (Jterms (b:=b) g k I marks) k b N (g+k+1)
    (fun t ht=>Jterms_small _ _ _ _ _ ht) (fun t ht=>Jterms_multiplier _ _ _ _ _ ht)
    [] (columnSupports b N)
    (fun s hs=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hs;simp) (columnSupports_nonempty b N hN)
    (by simp [columnSupports])
  simpa [Jmean,Jmean_width,Jterms_length] using hh

theorem Kmean_rational_fits {b N C R:ℕ} (hN:0<N) (k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) : RationalFits (Kmean_width R C N b) (Kmean b k I marks) := by
  have hh:=evalScore_rational_fits (Kterms (b:=b) k I marks) k b N 1
    (fun t ht=>Kterms_small _ _ _ _ ht) (fun t ht=>Kterms_multiplier _ _ _ _ ht)
    [] (columnSupports b N)
    (fun s hs=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hs;simp) (columnSupports_nonempty b N hN)
    (by simp [columnSupports])
  simpa [Kmean,Kmean_width,Kterms_length] using hh

def signedTermWidth (R C N b g k:ℕ):ℕ :=
  Jmean_width R N b g k+Kmean_width R C N b+g+k+3

theorem signedTerm_multiplier {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈signedTerms b g k I marks) : RationalFits (signedTermWidth R C N b g k) t.multiplier := by
  unfold signedTerms at ht
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    have hh:=RationalFits_mul (RationalFits_mul (RationalFits_nat 2) (Kmean_rational_fits (b:=b) hN k I marks))
      (Jterms_multiplier g k I marks u hu)
    exact RationalFits_mono (by unfold signedTermWidth;omega) hh
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    have hh:=RationalFits_mul (RationalFits_neg (Jmean_rational_fits (b:=b) hN g k I marks))
      (Kterms_multiplier k I marks u hu)
    exact RationalFits_mono (by unfold signedTermWidth;omega) hh

def signedScoreWidth (R C N b g k:ℕ):ℕ :=
  (R*(1+b*b*N*N)+C*R*R)*(signedTermWidth R C N b g k+b*(N+4)+2)

/-- Exact all-prefix signed score physical numerator and positive denominator
have polynomial widths; the selected candidate need not be assumed. -/
theorem signedScore_rational_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken b N)) (supports:List (List (ColumnToken b N)))
    (hsupport:∀s∈supports,s.length≤N) (hpos:∀s∈supports,s≠[]) (hnum:pre.length+supports.length≤b) :
    RationalFits (signedScoreWidth R C N b g k) (evalScore (signedTerms b g k I marks) pre supports) := by
  have hh:=evalScore_rational_fits (signedTerms b g k I marks) k b N (signedTermWidth R C N b g k)
    (fun t ht=>signedTerms_small _ _ _ _ _ ht) (fun t ht=>signedTerm_multiplier hN _ _ _ _ _ ht)
    pre supports hsupport hpos hnum
  simpa [signedScoreWidth,signedTerms_length] using hh

/-- Every prefix length in the literal column-selector recursion gives the
same polynomial-width bound, with exactly the remaining ordered supports. -/
theorem signedScore_column_prefix_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (hpre:pre.length≤b) :
    RationalFits (signedScoreWidth R C N b g k)
      (evalScore (signedTerms b g k I marks) pre ((columnSupports b N).drop pre.length)) := by
  apply signedScore_rational_fits hN
  · intro s hs
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp (List.mem_of_mem_drop hs)
    simp
  · intro s hs
    exact columnSupports_nonempty b N hN s (List.mem_of_mem_drop hs)
  · simp [columnSupports,List.length_drop]
    omega

end SharpSparseBases.Algorithm
