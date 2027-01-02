module
public import Erdos1189.PhysicalControlNecessity
public import Erdos1189.ConstructionCover

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The original physical labelled construction is irreducible, including
against every arbitrary reassignment of any proper subfamily. -/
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
  refine ⟨construction_rows_coverable w p d hQ hcExact hAlphabet hb hs ht hd hDp
      (fun j=>(hW j).2) hsmall hlarge,?_⟩
  intro R hProper hCovers
  obtain ⟨a,ha⟩:=hCovers
  have hDL (j:Fin b) (q:Q (large j)) : (∑ v,c (large j) q v)=p (large j) q-D := by
    rw [hcExact,hlarge]
  have hDS (i:I) (hi:∀ k:Fin b,large k≠i) (q:Q i) : (∑ v,c i q v)=p i q-1 := by
    rw [hcExact,hsmall i hi]
  have he:=physical_control_retained_univ p R a hh hD hs hl hQ hp hc hbig hP hDp hDc hcost
    m hcardAll hprime hinj hprodAll H N hH hN hmoment X hX hBadRate hfree hLargeP C hC hCP hRate
    hqx hnx hb ht hW hDL hDS hw dummy hOccurs hPair ha
  subst R
  exact (lt_irrefl _) hProper

end Erdos1189
