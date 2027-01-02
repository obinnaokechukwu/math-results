module
public import Erdos1189.SmallCodeForced
public import Erdos1189.ActiveSwitchAvailable
public import Erdos1189.LargeAlphabetWeight
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- All physical original row identities are necessary once the
actual root/switch and all bin codeword bijections, all original
pattern rows, and the exact surviving active alphabet sizes hold.
This is the deterministic completion of Proposition control. -/
theorem physical_table_saturated {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (eRoot:↥(actualRootSurvivors p R a)≃Fin b)
    (hRoot:∀ z i,2*(actualSwitchSurvivors p R a i z.val).card<t i↔eRoot z=i)
    (eCode:∀ i,ActualBinCodeword p R a i≃Q i)
    (hCode:∀ i z q,4*h*(actualCodeSurvivors p R a i q z).card<p i q↔eCode i z=q)
    (hb:b≤root) (hs:∀ i v,l i≤s i v) (hl:∀ i,0<l i)
    (hQ:∀ i,Fintype.card (Q i)=(l i)^h)
    (hD:∀ j q,D≤p (large j) q)
    (hcD:∀ j q,∑ v,c (large j) q v=p (large j) q-D)
    (hW:∀ j,0<W j ∧ W j+1<D)
    (dummy:∀ i,Q i)
    (hPattern:∀ r:ConstructionPattern Q w,Sum.inl r∈R)
    (hSmall:∀ i,(∀ j:Fin b,large j≠i) → ∀ q v,
      codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) i q v⊆R)
    (hExact:∀ (i:Fin b) (j:{j:Fin b // j≤ i}) (q:Q (large j.val))
      (v:ActualBinCodeword p R a (large j.val)),
      4*h*(actualCodeSurvivors p R a (large j.val) q v).card<p (large j.val) q →
      ∀ y∈actualSwitchSurvivors p R a i (eRoot.symm i).val,
        (activePrimeAlphabet p R a i j q v y).card=W j.val+(if j.val< i then 1 else 0)) :
    R=Finset.univ := by
  let Row:=ConstructionRow w root s t l D c W
  let BRoot:=rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
  let BCode:=codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
  let BSwitch:=rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
  let BPrime:=codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
  let BSP:=switchPrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)
  have hRootRet:BRoot⊆R := by
    have hh:Fintype.card (↥(actualRootSurvivors p R a))=b:=by
      simpa only [Fintype.card_fin] using Fintype.card_congr eRoot
    have hs':(actualRootSurvivors p R a).card=b:=by simpa only [Fintype.card_coe] using hh
    exact unary_budget_saturated R BRoot (fun r=>a r .root) hb rootBlock_card hs'
  have hCodeRet (i:I) (v:Fin h):BCode i v⊆R := by
    have hcard:Fintype.card (ActualBinCodeword p R a i)=(l i)^h:=
      (Fintype.card_congr (eCode i)).trans (hQ i)
    exact code_unary_budget_saturated R (BCode i) (fun r v=>a r (.code i v)) (l i)
      (hl i) (hs i) (codeUnaryBlock_card i) hcard v
  have hswNonempty (i:Fin b):(actualSwitchSurvivors p R a i (eRoot.symm i).val).Nonempty := by
    have hactive:2*(actualSwitchSurvivors p R a i (eRoot.symm i).val).card<t i:=
      (hRoot (eRoot.symm i) i).mpr (eRoot.apply_symm_apply i)
    have ht:0<t i:=by omega
    apply Finset.card_pos.mp
    apply switchSurvivors_pos R (BSwitch i) (fun r=>a r .root) (fun r=>a r (.switch i)) (eRoot.symm i).val
    rw [rootSwitchBlock_card]
    change t i-1<t i
    omega
  have hCodeSurv (j:Fin b) (q:Q (large j)):
      D≤(actualCodeSurvivors p R a (large j) q ((eCode (large j)).symm q)).card :=
    actual_code_survivors_ge p R a (large j) q _ D (hD j q) (le_of_eq (hcD j q))
  have hSat (i:Fin b) (j:{j:Fin b // j≤ i}) (q:Q (large j.val))
      (y:Fin (t i)) (hy:y∈actualSwitchSurvivors p R a i (eRoot.symm i).val):
      (actualCodeSurvivors p R a (large j.val) q ((eCode (large j.val)).symm q)).card=D ∧
      BSP i j q⊆R ∧ ∀ r∈BSP i j q,a r (.switch i)=y := by
    let v:ActualBinCodeword p R a (large j.val):=(eCode (large j.val)).symm q
    have hv:4*h*(actualCodeSurvivors p R a (large j.val) q v).card<p (large j.val) q :=
      (hCode _ v q).mpr ((eCode (large j.val)).apply_symm_apply q)
    have hExact':=(hExact i j q v hv y hy)
    let k:=W j.val+(if j.val< i then 1 else 0)
    have hk:k≤D:=by unfold k;have h:= (hW j.val).2;split <;> omega
    have hB:(BSP i j q).card=D-k:=by
      rw [switchPrimeBlock_card]
      unfold k
      omega
    exact active_budget_saturated R (BSP i j q)
      (fun r=>a r (.switch i)) (fun r=>a r (.prime (large j.val) q)) y
      (actualCodeSurvivors p R a (large j.val) q v) (hCodeSurv _ _) hk hB hExact'
  have hLargeRet (j:Fin b) (q:Q (large j)) (v:Fin h):BPrime (large j) q v⊆R := by
    let vcode:ActualBinCodeword p R a (large j):=(eCode (large j)).symm q
    let y:Fin (t j):=(hswNonempty j).choose
    have hy:y∈actualSwitchSurvivors p R a j (eRoot.symm j).val:=(hswNonempty j).choose_spec
    have hcount:(actualCodeSurvivors p R a (large j) q vcode).card=D:=(hSat j ⟨j,le_rfl⟩ q y hy).1
    have hB:∑ v,(BPrime (large j) q v).card=p (large j) q-D:=by
      calc
        _ = ∑ v,c (large j) q v:=Finset.sum_congr rfl (fun v _=>codePrimeBlock_card _ _ _)
        _ = _:=hcD j q
    exact (code_budget_saturated R (BPrime (large j) q)
      (fun r v=>a r (.code (large j) v)) (fun r=>a r (.prime (large j) q))
      (fun v=>(vcode v).val) (hD j q) hB hcount).1 v
  have hPrimeRet (i:I) (q:Q i) (v:Fin h):BPrime i q v⊆R := by
    by_cases he:∃ j:Fin b,large j=i
    · obtain ⟨j,rfl⟩:=he
      exact hLargeRet j q v
    · exact hSmall i (fun j hj=>he ⟨j,hj⟩) q v
  have hSPRet (i:Fin b) (j:{j:Fin b // j≤ i}) (q:Q (large j.val)):BSP i j q⊆R :=
    (hSat i j q (hswNonempty i).choose (hswNonempty i).choose_spec).2.1
  have hSwitchRet (i:Fin b):BSwitch i⊆R := by
    let q:=dummy (large i)
    let B:=BSP i ⟨i,le_rfl⟩ q
    have hB:B.card=D-W i:=by
      rw [switchPrimeBlock_card]
      simp
    have hBpos:0<B.card:=by
      rw [hB]
      have h:= (hW i).2
      omega
    obtain ⟨r,hr⟩:=Finset.card_pos.mp hBpos
    let y0:Fin (t i):=(hswNonempty i).choose
    have hy0:y0∈actualSwitchSurvivors p R a i (eRoot.symm i).val:=(hswNonempty i).choose_spec
    have hsingle:actualSwitchSurvivors p R a i (eRoot.symm i).val={y0} := by
      ext y
      constructor
      · intro hy
        apply Finset.mem_singleton.mpr
        exact ((hSat i ⟨i,le_rfl⟩ q y hy).2.2 r hr).symm.trans
          ((hSat i ⟨i,le_rfl⟩ q y0 hy0).2.2 r hr)
      · intro hy
        rwa [Finset.mem_singleton.mp hy]
    have hcard:(actualSwitchSurvivors p R a i (eRoot.symm i).val).card=1:=by rw [hsingle,Finset.card_singleton]
    let C:=switchApplicable R (BSwitch i) (fun r=>a r .root) (eRoot.symm i).val
    have hmem (r:Row) (hr:r∈C):r∈R∧r∈BSwitch i:=by
      simp only [C,switchApplicable,Finset.mem_filter,Finset.mem_inter] at hr
      exact hr.1
    have hsub:C⊆BSwitch i:=fun r hr=>(hmem r hr).2
    have hs:=switchSurvivors_card_add R (BSwitch i) (fun r=>a r .root) (fun r=>a r (.switch i)) (eRoot.symm i).val
    change (actualSwitchSurvivors p R a i (eRoot.symm i).val).card+(C.image (fun r=>a r (.switch i))).card=t i at hs
    have he:(C.image (fun r=>a r (.switch i))).card=(BSwitch i).card:=by
      rw [rootSwitchBlock_card]
      omega
    have hEq:C=BSwitch i:=(exclusion_budget_saturated _ _ _ hsub he).1
    intro r hr
    exact (hmem r (hEq.symm ▸ hr)).1
  apply Finset.eq_univ_of_forall
  intro r
  rcases r with r|r
  · exact hPattern r
  · rcases r with k|r
    · exact hRootRet (constructionBlock_mem _ _ |>.mpr ⟨k,rfl⟩)
    · rcases r with r|r
      · obtain ⟨i,v,k⟩:=r
        exact hCodeRet i v (constructionBlock_mem _ _ |>.mpr ⟨k,rfl⟩)
      · rcases r with r|r
        · obtain ⟨i,k⟩:=r
          exact hSwitchRet i (constructionBlock_mem _ _ |>.mpr ⟨k,rfl⟩)
        · rcases r with r|r
          · obtain ⟨i,q,v,k⟩:=r
            exact hPrimeRet i q v (constructionBlock_mem _ _ |>.mpr ⟨k,rfl⟩)
          · obtain ⟨i,j,q,k⟩:=r
            exact hSPRet i j q (constructionBlock_mem _ _ |>.mpr ⟨k,rfl⟩)

end Erdos1189
