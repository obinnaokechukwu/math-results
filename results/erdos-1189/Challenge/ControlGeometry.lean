module
public import Challenge.AreaAndReciprocal

@[expose] public section

section

-- Statement dependency source: Erdos1189/ConstructionParameters.lean

namespace Erdos1189

structure ConstructionParameters (ε C:ℝ) where
  eta : ℝ
  alpha : ℝ
  mu : ℝ
  lam : ℝ
  delta : ℝ
  theta : ℝ
  h : ℕ
  moment : ℕ
  eta_pos : 0<eta
  eta_small : eta<1/20
  eta_loss : eta≤ε/1000
  alpha_pos : 0<alpha
  alpha_gap : alpha<eta/10
  alpha_loss : alpha≤ε/(1000*(C+1))
  mu_pos : 0<mu
  mu_gap : mu<alpha/10
  lam_pos : 0<lam
  lam_gap : lam<mu/10
  delta_pos : 0<delta
  delta_gap : delta<lam/10
  delta_loss : delta≤ε*lam/1000
  h_eq : h=⌈1/delta⌉₊
  h_large : 1≤delta*(h:ℝ)
  theta_pos : 0<theta
  theta_loss : (h:ℝ)*theta≤ε/1000
  moment_gap : 6<(moment:ℝ)*(mu/2-lam)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/BalancedCodeCounts.lean

namespace Erdos1189

open Finset

def balancedCodeCount (p d h:ℕ) (v:Fin h) : ℕ :=
  (p-d)/h + if v.val<(p-d)%h then 1 else 0

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ControlMomentScalars.lean

namespace Erdos1189

open Filter

open scoped Topology

theorem control_moment_scalar_bounds {ε C:ℝ} (P:ConstructionParameters ε C)
    (K M:ℝ) (hK:0≤K) (hM:0≤M) :
    ∃ C0:ℝ,0≤C0∧∀ᶠ x:ℝ in atTop,
      let H:=C0*(1+Real.log x)^(2*(P.moment*P.h))*x^((P.moment:ℝ)*P.lam)
      let L:=x^(P.mu/2)
      let N:=⌊L⌋₊
      0<L ∧ 0<N ∧ 0≤H ∧ x*H/L^P.moment<x⁻¹^4 ∧ x*H/(N:ℝ)^P.moment<x⁻¹^4 ∧
      ∀ n tags:ℕ,(n:ℝ)≤K*(1+Real.log x)→
        tags≤(n+1)^P.h*⌊x^P.lam⌋₊→
        (tags:ℝ)^P.moment*
          (((P.moment*P.h+1:ℕ):ℝ)+(1+8*(P.h:ℝ)*M+(n:ℝ)))^(P.moment*P.h)≤H := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SwitchPrimeAlphabet.lean

namespace Erdos1189

open scoped BigOperators

open scoped Classical

section Actual

variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]

variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}

variable {w:ConstructionType large u x → ℕ} {root:ℕ}

variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}

variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W

local notation "Block" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def allSwitchPrimeRows [∀ a,Fintype (Q a)] (i:Fin b) : Finset Row :=
  (Finset.univ:Finset {j:Fin b // j ≤ i}).biUnion (fun j=>
    (Finset.univ:Finset (Q (large j.val))).biUnion (fun q=>Block i j q))

end Actual

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PatternPrimeRosters.lean

namespace Erdos1189

open scoped BigOperators Classical

abbrev ConstructionPrime (I:Type*) (Q:I → Type*) := Σ a:I,Q a

noncomputable def patternPrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  r.1.val.attach.image (fun a=>⟨a.val,r.2.1 a⟩)

noncomputable def constructionLargePrime {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} (large:Fin b ↪ I) (q:ConstructionPrime I Q) : Prop :=
  ∃ j:Fin b,large j=q.1

noncomputable def patternSmallPrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  (patternPrimeSet r).filter (fun q=>¬constructionLargePrime large q)

noncomputable def patternLargePrimeSet {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionPrime I Q) :=
  (patternPrimeSet r).filter (constructionLargePrime large)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PartialEscape.lean

namespace Erdos1189

open scoped BigOperators Classical

noncomputable def compatibleRows {I R:Type*} [DecidableEq I]
    {A:I → Type*} [∀ i,DecidableEq (A i)]
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i)
    (B:Finset I) (z:∀ i,A i) : Finset R :=
  T.filter (fun r=>∀ q∈E r∩B,z q=v r q)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/InactiveRootEscape.lean

namespace Erdos1189

open scoped BigOperators Classical

section Inactive

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}

variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]

variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}

variable {w:ConstructionType large u x → ℕ} {root:ℕ}

variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}

variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W

local notation "Pat" => ConstructionPattern Q w

local notation "Prime" => ConstructionPrime I Q

local notation "BlockSP" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def retainedPatterns (R:Finset Row) : Finset Pat :=
  Finset.univ.filter (fun r=>Sum.inl r∈R)

noncomputable def allSmallPrimes (large:Fin b ↪ I) : Finset Prime :=
  Finset.univ.filter (fun q=>¬constructionLargePrime large q)

noncomputable def allLargePrimes (large:Fin b ↪ I) : Finset Prime :=
  Finset.univ.filter (constructionLargePrime large)

noncomputable def smallCompatiblePatterns (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (z:∀ q:Prime,Fin (p q.1 q.2)) : Finset Pat :=
  compatibleRows (retainedPatterns R) patternPrimeSet
    (fun r q=>a (.inl r) (.prime q.1 q.2)) (allSmallPrimes large) z

end Inactive

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActualCommonGoodSample.lean

namespace Erdos1189

open scoped BigOperators Classical

noncomputable def actualJointSampleMass {C P:Type*} [Fintype P]
    (p:P → ℕ) (codeMass:C → ℝ)
    (μ:C → ∀ q,Fin (p q) → ℝ) (z:C × Word p) : ℝ :=
  codeMass z.1*finiteProductMass (μ z.1) z.2

theorem actual_common_good_sample {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    {C:Type*} [Fintype C]
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (codeMass:C → ℝ) (hc:∀ c,0≤codeMass c) (hct:∑ c,codeMass c=1)
    (μ:C → ∀ q:ConstructionPrime I Q,Fin (p q.1 q.2) → ℝ)
    (hm:∀ c q z,0≤μ c q z) (ht:∀ c q,∑ z:Fin (p q.1 q.2),μ c q z=1)
    (v:C → ConstructionPrime I Q → ℝ) (hv:∀ c q,0≤v c q)
    (hval:∀ c q z,μ c q z≤v c q)
    (m:ℕ) (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprod:∀ r∈retainedPatterns R,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H L:ℝ) (hH:0≤H) (hL:0<L)
    (hmoment:∀ c,(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+∑ q,v c q))^(m*h)≤H)
    (hbound:(x:ℝ)*H/L^m<1) :
    let J:= (retainedPatterns R).image (patternLargePrimeSet (Q:=Q) (w:=w))
    ((∑ z:C × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
      if (∃ j:↥J,L<(((smallCompatiblePatterns p R a z.2).filter
        (fun r=>patternLargePrimeSet r=j.val)).card:ℝ))
      then actualJointSampleMass (fun q:ConstructionPrime I Q=>p q.1 q.2) codeMass μ z else 0)≤(x:ℝ)*H/L^m) ∧
    ∃ z:C × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
      0<actualJointSampleMass (fun q:ConstructionPrime I Q=>p q.1 q.2) codeMass μ z ∧
      ∀ J:Finset (ConstructionPrime I Q),
        (((smallCompatiblePatterns p R a z.2).filter (fun r=>patternLargePrimeSet r=J)).card:ℝ)≤L := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActiveSwitchAvailable.lean

namespace Erdos1189

open scoped BigOperators

open scoped Classical

section Active

variable {I:Type*} [DecidableEq I] {Q:I → Type*}

variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]

variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}

variable {w:ConstructionType large u x → ℕ} {root:ℕ}

variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}

variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W

local notation "Coord" => ConstructionCoordinate I Q h b

local notation "Prime" => ConstructionPrime I Q

local notation "Block" => switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def switchRowsAtPrime (i:Fin b) (q:Prime) : Finset Row :=
  (allSwitchPrimeRows i).filter (fun r=>(.prime q.1 q.2:Coord)∈constructionRowSupport r)

noncomputable def availableAfterActive (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ i,ActualBinCodeword p R a i) (i:Fin b) (y:Fin (t i)) (q:Prime) :
    Finset (Fin (p q.1 q.2)) :=
  actualCodeSurvivors p R a q.1 q.2 (code q.1)\
    switchExcluded R (switchRowsAtPrime i q) (fun r=>a r (.switch i))
      (fun r=>a r (.prime q.1 q.2)) y

end Active

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActiveFreeAlphabetBounds.lean

namespace Erdos1189

open scoped BigOperators Classical

section Active

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}

variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]

variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}

variable {w:ConstructionType large u x → ℕ} {root:ℕ}

variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}

variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W

local notation "Prime" => ConstructionPrime I Q

noncomputable def activeFixedPrimes (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p))
    (code:∀ j,ActualBinCodeword p R a j) (i:Fin b) : Finset Prime :=
  (allLargePrimes large).filter (fun q=>
    (∃ j:{j:Fin b // j≤ i},large j.val=q.1) ∧
      4*h*(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card<p q.1 q.2)

end Active

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PhysicalActiveFree.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem physical_active_free {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (z:Fin root) (hz:z∈actualRootSurvivors p R a)
    (i:Fin b) (y:Fin (t i)) (hy:y∈actualSwitchSurvivors p R a i z)
    (hinactive:∀ j≠i,t j≤2*(actualSwitchSurvivors p R a j z).card)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i' then 1 else 0))))<t i')
    (code:∀ j,ActualBinCodeword p R a j)
    (small:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hsmall:∀ q∈allSmallPrimes large,small q∈actualCodeSurvivors p R a q.1 q.2 (code q.1))
    (fixedWord:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hchosen:∀ q∈activeFixedPrimes p R a code i,
      fixedWord q∈availableAfterActive p R a code i y q)
    (hNoFull:∀ r∈smallCompatiblePatterns p R a small,
      patternLargePrimeSet r⊆activeFixedPrimes p R a code i →
      ¬∀ q∈patternLargePrimeSet r,fixedWord q=a (.inl r) (.prime q.1 q.2))
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (hgood:∀ J:Finset (ConstructionPrime I Q),
      ((smallCompatiblePatterns p R a small).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hD:0<D) (hW:∀ j,0<W j ∧ W j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ q∈allLargePrimes large,D≤(actualCodeSurvivors p R a q.1 q.2 (code q.1)).card)
    (hunique:∀ j q q',4*h*(actualCodeSurvivors p R a j q (code j)).card<p j q →
      4*h*(actualCodeSurvivors p R a j q' (code j)).card<p j q' → q=q')
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1) :
    ¬RowCovers constructionRowSupport R a := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/RootActivationForced.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem physical_root_requires_active {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (hh:0<h) (hD:0<D)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hp:∀ i q,0<p i q) (hc:∀ i q,(∑ v,c i q v)<p i q)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i,(∀ j:Fin b,large j≠i) → ∀ q,16*h*(l i)^h≤p i q)
    (hDp:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-W j.val-(if j.val< i then 1 else 0))))<t i)
    (m:ℕ) (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprod:∀ r∈retainedPatterns R,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H L:ℝ) (hH:0≤H) (hL:0<L)
    (hmoment:(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+
        (Fintype.card I:ℝ)))^(m*h)≤H)
    (hbad:(x:ℝ)*H/L^m<1)
    (hfree:L*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+
      8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hcover:RowCovers constructionRowSupport R a)
    (z:↥(actualRootSurvivors p R a)) :
    ∃ i,2*(actualSwitchSurvivors p R a i z.val).card<t i := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TestCandidateRoster.lean

namespace Erdos1189

open scoped BigOperators Classical

noncomputable def smallTypeBins {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) : Finset I :=
  A.val.filter (fun i=>∀ j:Fin b,large j≠i)

abbrev SmallTypeTuple {I:Type*} [DecidableEq I] {Q:I → Type*} {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) :=
  ∀ i:↥(smallTypeBins A),Q i.val

abbrev TestCandidate {I:Type*} [DecidableEq I] {Q:I → Type*} {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (i:Fin b) :=
  Σ z:ConstructionLabel w i,SmallTypeTuple (Q:=Q) z.1.val

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PhysicalSlotsInduction.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem physical_slots_induction {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ)
    (R:Finset (ConstructionRow w root s t l D c (constructionWstar w)))
    (a:ConstructionRow w root s t l D c (constructionWstar w) → Word (constructionAlphabet root s t p))
    (eRoot:↥(actualRootSurvivors p R a)≃Fin b)
    (hRoot:∀ z i,2*(actualSwitchSurvivors p R a i z.val).card<t i↔eRoot z=i)
    (hcost:∀ i',2*(∑ j:{j:Fin b // j≤ i'},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i' then 1 else 0))))<t i')
    (hs:∀ j v,l j≤s j v) (hl:∀ j,0<l j)
    (hQcode:∀ j,Fintype.card (Q j)=(l j)^h)
    (hc:∀ j q,(∑ v,c j q v)≤p j q)
    (hbig:∀ j q v,2*p j q<4*h*c j q v)
    (small:Finset I) (hsmallExact:∀ j,j∈small↔∀ k:Fin b,large k≠j)
    (T:∀ j:I,Finset (ActualBinCodeword p R a j))
    (t':∀ j,Q j → Option (↥(T j))) (res:∀ j q,Finset (Fin (p j q)))
    (hT:∀ j,(T j).Nonempty)
    (hrestr:∀ j∈small,∀ q v,t' j q=some v↔
      4*h*(actualCodeSurvivors p R a j q v.val).card<p j q)
    (hunique:∀ j∈small,∀ v q q',t' j q=some v → t' j q'=some v → q=q')
    (hres:∀ j∈small,∀ q v,t' j q=some v → res j q⊆actualCodeSurvivors p R a j q v.val)
    (hA:∀ j∈small,∀ q v,(reservedAlphabet (t' j q) (res j q)
      (fun z:↥(T j)=>actualCodeSurvivors p R a j q z.val) v).Nonempty)
    (hM:∀ j∈small,∀ q a',
      reservationMarginal (t' j q) (res j q) (fun v:↥(T j)=>actualCodeSurvivors p R a j q v.val) a'≤
        1/(Fintype.card (Q j):ℝ))
    (hHalf:∀ j∈small,∀ q a',¬((res j q).card=1 ∧ a'∈res j q) →
      reservationMarginal (t' j q) (res j q) (fun v:↥(T j)=>actualCodeSurvivors p R a j q v.val) a'≤
        1/(2*(Fintype.card (Q j):ℝ)))
    (history:∀ j,↥(T j)) (smallWord:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (hpos:0<finiteProductMass (globalSymbolMass T p small t' res
      (fun j q v=>actualCodeSurvivors p R a j q v) history) smallWord)
    (hcard:∀ r∈retainedPatterns R,r.1.val.card≤h)
    (N:ℕ) (X:ℝ) (hX:2≤X)
    (hgood:∀ J:Finset (ConstructionPrime I Q),
      ((smallCompatiblePatterns p R a smallWord).filter (fun r=>patternLargePrimeSet r=J)).card≤N)
    (hbad:let S:=fun j q v=>actualCodeSurvivors p R a j q v
      let μ:=globalSymbolMass T p small t' res S
      (∑ v:(∀ j,↥(T j)) × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)),
        if (∃ J:Finset (ConstructionPrime I Q),
            N<((smallCompatiblePatterns p R a v.2).filter (fun r=>patternLargePrimeSet r=J)).card)
        then globalCodeMass T v.1*finiteProductMass (μ v.1) v.2 else 0)≤X⁻¹^4)
    (hD:0<D) (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1≤D)
    (hp:∀ q:ConstructionPrime I Q,0<p q.1 q.2)
    (hP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (hd:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hQ:∀ j,0<Fintype.card (Q j)) (hqx:∀ j q,(p (large j) q:ℝ)≤X)
    (hnx:∀ i (r:TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (dummy:∀ j,Q j)
    (hcover:RowCovers constructionRowSupport R a) :
    (∀ j:Fin b,∃ e:ActualBinCodeword p R a (large j)≃Q (large j),
      ∀ v q,4*h*(actualCodeSurvivors p R a (large j) q v).card<p (large j) q↔e v=q) ∧
    ∀ r:ConstructionPattern Q w,r∈retainedPatterns R ∧
      ∀ q∈patternSmallPrimeSet r,(res q.1 q.2).card=1 ∧ a (.inl r) (.prime q.1 q.2)∈res q.1 q.2 := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PhysicalControlNecessity.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem physical_control_retained_univ {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c (constructionWstar w)))
    (a:ConstructionRow w root s t l D c (constructionWstar w) → Word (constructionAlphabet root s t p))
    (hh:0<h) (hD:0<D)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hp:∀ i q,0<p i q) (hc:∀ i q,(∑ v,c i q v)<p i q)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i,(∀ j:Fin b,large j≠i) → ∀ q,16*h*(l i)^h≤p i q)
    (hDp:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i then 1 else 0))))<t i)
    (m:ℕ) (hcardAll:∀ A:ConstructionType large u x,A.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprodAll:∀ r:ConstructionPattern Q w,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H:ℝ) (N:ℕ) (hH:0≤H) (hN:0<N)
    (hmoment:(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+
        (Fintype.card I:ℝ)))^(m*h)≤H)
    (X:ℝ) (hX:2≤X) (hBadRate:(x:ℝ)*H/(N:ℝ)^m≤X⁻¹^4)
    (hfree:(N:ℝ)*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+
      8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hLargeP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hqx:∀ j q,(p (large j) q:ℝ)≤X)
    (hnx:∀ i (r:TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (hb:b≤root) (ht:∀ i,0<t i)
    (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1<D)
    (hDL:∀ j q,(∑ v,c (large j) q v)=p (large j) q-D)
    (hDS:∀ i,(∀ k:Fin b,large k≠i) → ∀ q,(∑ v,c i q v)=p i q-1)
    (hw:∀ A,0<w A) (dummy:∀ i,Q i)
    (hOccurs:∀ i,(∀ k:Fin b,large k≠i) → ∃ A:ConstructionType large u x,i∈A.val)
    (hPair:∀ j i:Fin b,j< i → u (large j)*u (large i)≤x)
    (hcover:RowCovers constructionRowSupport R a) : R=Finset.univ := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PhysicalControlProposition.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem construction_rows_irreducible {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ}
    (p:∀ a,Q a → ℕ)
    (hh:0<h) (hD:0<D)
    (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hp:∀ i q,0<p i q) (hc:∀ i q,(∑ v,c i q v)<p i q)
    (hbig:∀ i q v,2*p i q<4*h*c i q v)
    (hP:∀ i,(∀ j:Fin b,large j≠i) → ∀ q,16*h*(l i)^h≤p i q)
    (hDp:∀ j q,D≤p (large j) q)
    (hDc:∀ j q,(∑ v,c (large j) q v)≤p (large j) q-D)
    (hcost:∀ i,2*(∑ j:{j:Fin b // j≤ i},(∑ _q:Q (large j.val),
      (D-constructionWstar w j.val-(if j.val< i then 1 else 0))))<t i)
    (m:ℕ) (hcardAll:∀ A:ConstructionType large u x,A.val.card≤h)
    (hprime:∀ q:ConstructionPrime I Q,(p q.1 q.2).Prime)
    (hinj:Function.Injective (fun q:ConstructionPrime I Q=>p q.1 q.2))
    (hprodAll:∀ r:ConstructionPattern Q w,(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x)
    (H:ℝ) (N:ℕ) (hH:0≤H) (hN:0<N)
    (hmoment:(Fintype.card (Σ A:ConstructionType large u x,Fin (w A)):ℝ)^m*
      (((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ))+
        (Fintype.card I:ℝ)))^(m*h)≤H)
    (X:ℝ) (hX:2≤X) (hBadRate:(x:ℝ)*H/(N:ℝ)^m≤X⁻¹^4)
    (hfree:(N:ℝ)*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+
      8*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hLargeP:∀ q∈allLargePrimes large,8*h*D≤p q.1 q.2)
    (C:ℝ) (hC:2/(D:ℝ)≤C)
    (hCP:∀ q∈allLargePrimes large,16*(h:ℝ)/(p q.1 q.2:ℝ)≤C)
    (hRate:(((b+1)^h*N:ℕ):ℝ)*C*Real.exp
      (2*(b:ℝ)/(D:ℝ)+16*(h:ℝ)*(∑ q:ConstructionPrime I Q,1/(p q.1 q.2:ℝ)))≤1)
    (hqx:∀ j q,(p (large j) q:ℝ)≤X)
    (hnx:∀ i (r:TestCandidate (Q:=Q) w i),(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    (hb:b≤root) (ht:∀ i,0<t i)
    (hW:∀ j,0<constructionWstar w j ∧ constructionWstar w j+1<D)
    (d:I → ℕ) (hcExact:∀ i q,∑ v,c i q v=p i q-d i)
    (hd:∀ i q,d i≤p i q)
    (hsmall:∀ i,(∀ j:Fin b,large j≠i) → d i=1)
    (hlarge:∀ j,d (large j)=D)
    (hAlphabet:∀ z,0<constructionAlphabet root s t p z)
    (hw:∀ A,0<w A) (dummy:∀ i,Q i)
    (hOccurs:∀ i,(∀ k:Fin b,large k≠i) → ∃ A:ConstructionType large u x,i∈A.val)
    (hPair:∀ j i:Fin b,j< i → u (large j)*u (large i)≤x)
    : RowIrreducible (constructionAlphabet root s t p) constructionRowSupport
      (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/GeometricPrimeBins.lean

namespace Erdos1189

open Finset

noncomputable def geometricBinCount (lo hi β:ℝ) : ℕ :=
  ⌈Real.log (hi/lo)/Real.log β⌉₊+1

noncomputable def geometricBinEnd (lo hi β:ℝ) (j:ℕ) : ℕ :=
  ⌊min hi (lo*β^(j+1))⌋₊

noncomputable def geometricBinPrimes (lo hi β:ℝ) (R:Finset ℕ) (j:ℕ) : Finset ℕ :=
  (Nat.primesLE (geometricBinEnd lo hi β j)).filter
    (fun p=>lo*β^j<(p:ℝ) ∧ p∉R)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrimeBinRounding.lean

namespace Erdos1189

open Finset

open scoped BigOperators

noncomputable def binRoot (h m:ℕ) : ℝ := (m:ℝ)^(1/(h:ℝ))

noncomputable def binLevel (h m:ℕ) : ℕ := ⌊binRoot h m⌋₊

theorem binRoot_nonneg (h m:ℕ) :0≤binRoot h m:=by unfold binRoot;positivity

theorem binRoot_pow (h m:ℕ) (hh:0<h) : (binRoot h m)^h=(m:ℝ) := by
  have hhR:(h:ℝ)≠0:=by exact_mod_cast hh.ne'
  unfold binRoot
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ hhR,Real.rpow_one]

theorem binLevel_pow_le (h m:ℕ) (hh:0<h) : (binLevel h m)^h≤m := by
  have hF: (binLevel h m:ℝ)≤binRoot h m:=Nat.floor_le (binRoot_nonneg h m)
  have hP:=pow_le_pow_left₀ (Nat.cast_nonneg (binLevel h m)) hF h
  rw [binRoot_pow h m hh] at hP
  exact_mod_cast hP

noncomputable def roundedBin (h:ℕ) (hh:0<h) (B:Finset ℕ) : Finset ℕ :=
  Classical.choose (exists_subset_card_eq (binLevel_pow_le h B.card hh))

theorem roundedBin_card (h:ℕ) (hh:0<h) (B:Finset ℕ) :
    (roundedBin h hh B).card=(binLevel h B.card)^h :=
  (Classical.choose_spec (exists_subset_card_eq (binLevel_pow_le h B.card hh))).2

noncomputable def roundedBinCodeEquiv (h:ℕ) (hh:0<h) (B:Finset ℕ) :
    (Fin h→Fin (binLevel h B.card))≃↥(roundedBin h hh B) :=
  Fintype.equivOfCardEq (by simp [roundedBin_card])

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActualPrimeBinRoster.lean

namespace Erdos1189

open Finset

open scoped BigOperators

structure PrimeBinParameters where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  β : ℝ
  reserve : Finset ℕ
  threshold : ℕ
  h : ℕ
  lo_pos : 0<lo
  lo_mid : lo≤mid
  mid_hi : mid≤hi
  ratio_gt : 1<β
  threshold_pos : 0<threshold
  h_pos : 0<h

abbrev RawPrimeBin (P:PrimeBinParameters) :=
  Fin (geometricBinCount P.lo P.mid P.β) ⊕ Fin (geometricBinCount P.mid P.hi P.β)

noncomputable def rawPrimeBin (P:PrimeBinParameters) : RawPrimeBin P→Finset ℕ
  | .inl j=>geometricBinPrimes P.lo P.mid P.β P.reserve j.val
  | .inr j=>geometricBinPrimes P.mid P.hi P.β P.reserve j.val

noncomputable def rawPrimeBinEnd (P:PrimeBinParameters) : RawPrimeBin P→ℕ
  | .inl j=>geometricBinEnd P.lo P.mid P.β j.val
  | .inr j=>geometricBinEnd P.mid P.hi P.β j.val

abbrev RetainedPrimeBin (P:PrimeBinParameters) := {a:RawPrimeBin P // P.threshold≤(rawPrimeBin P a).card}

noncomputable def retainedPrimeLevel (P:PrimeBinParameters) (a:RetainedPrimeBin P) : ℕ :=
  binLevel P.h (rawPrimeBin P a.val).card

abbrev RetainedPrimeCode (P:PrimeBinParameters) (a:RetainedPrimeBin P) :=
  Fin P.h→Fin (retainedPrimeLevel P a)

noncomputable def retainedPrimeLabel (P:PrimeBinParameters) (a:RetainedPrimeBin P)
    (q:RetainedPrimeCode P a) : ℕ := (roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val) q).val

noncomputable def retainedLargeIndex (P:PrimeBinParameters) : Finset (Fin (geometricBinCount P.mid P.hi P.β)) :=
  univ.filter fun j=>P.threshold≤(rawPrimeBin P (.inr j)).card

noncomputable def retainedLargeEmbedding (P:PrimeBinParameters) :
    Fin (retainedLargeIndex P).card↪RetainedPrimeBin P :=
  ⟨fun j=>⟨Sum.inr ((retainedLargeIndex P).orderIsoOfFin rfl j).val,
    (mem_filter.mp ((retainedLargeIndex P).orderIsoOfFin rfl j).property).2⟩,
    by intro i j h;apply ((retainedLargeIndex P).orderIsoOfFin rfl).injective
       apply Subtype.ext
       exact Sum.inr.inj (congrArg Subtype.val h)⟩

end Erdos1189

end
