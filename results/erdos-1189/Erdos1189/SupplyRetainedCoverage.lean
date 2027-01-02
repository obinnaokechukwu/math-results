module
public import Erdos1189.SupplyMandatory
public import Erdos1189.SupplySmallPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

def supplyLargeFactors (Y n:ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p=>Y<p)

theorem supply_factor_split {Y n:ℕ} (hn:0<n)
    (hSquare:∀ p∈supplyLargeFactors Y n,n.factorization p=1) :
    n=supplySmallPart Y n*(∏ p∈supplyLargeFactors Y n,p) := by
  classical
  have hSmall : supplySmallPart Y n=∏ p∈n.primeFactors.filter (fun p=>p≤Y),p^n.factorization p := by
    unfold supplySmallPart
    symm
    apply prod_subset
    · intro p hp
      have hh:=mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hh.2,Nat.prime_of_mem_primeFactors hh.1⟩
    · intro p hp hnot
      have hf:p∉n.primeFactors:=fun hh=>hnot (mem_filter.mpr ⟨hh,Nat.le_of_mem_primesLE hp⟩)
      have he:n.factorization p=0:=Finsupp.notMem_support_iff.mp hf
      simp [he]
  have hBig : (∏ p∈supplyLargeFactors Y n,p^n.factorization p)=∏ p∈supplyLargeFactors Y n,p := by
    apply prod_congr rfl
    intro p hp
    rw [hSquare p hp,pow_one]
  have hSplit:=prod_filter_mul_prod_filter_not n.primeFactors (fun p=>p≤Y) (fun p=>p^n.factorization p)
  have hEq:n.primeFactors.filter (fun p=>¬p≤Y)=supplyLargeFactors Y n:=by ext p;simp [supplyLargeFactors,not_le]
  rw [hEq,←hSmall,hBig] at hSplit
  exact (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans hSplit.symm

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Every actual retained integer with one retained prime per bin,
nonempty large part, permitted small factor, and the endpoint rounding
margin appears in the literal supply roster. The type and tuple are
recovered from its actual prime factorization. -/
theorem supply_retained_coverage (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hUpper:∀ a t,p (.prime a t)≤u a) (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime)
    (θ:ℝ) (hθ:0≤θ) (hu:∀ a t,(u a:ℝ)≤(1+θ)*(p (.prime a t):ℝ))
    {n:ℕ} (hn:0<n) (hSquare:∀ q∈supplyLargeFactors Y n,n.factorization q=1)
    (hRetained:∀ q∈supplyLargeFactors Y n,∃ a: I,∃ t:Q a,p (.prime a t)=q)
    (hNoPair:∀ a (s t:Q a),p (.prime a s)∈supplyLargeFactors Y n→
       p (.prime a t)∈supplyLargeFactors Y n→s=t)
    (hLarge:∃ j:Fin b,∃ t:Q (large j),p (.prime (large j) t)∈supplyLargeFactors Y n)
    (hLength:(supplyLargeFactors Y n).card≤h)
    (hSmallD:supplySmallPart Y n∣basePeriod Y) (hSmallH:supplySmallPart Y n≤H)
    (hMargin:(n:ℝ)*(1+θ)^h≤x) :
    n∈supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p := by
  classical
  let F:=supplyLargeFactors Y n
  have hChoice (q:F):∃ a:I,∃ t:Q a,p (.prime a t)=q.val:=hRetained q.val q.property
  let a (q:F):I:=Classical.choose (hChoice q)
  let t (q:F):Q (a q):=Classical.choose (Classical.choose_spec (hChoice q))
  have hRead (q:F):p (.prime (a q) (t q))=q.val:=
    Classical.choose_spec (Classical.choose_spec (hChoice q))
  have ha:Function.Injective a:=by
    intro f g he
    let z:Q (a f):=cast (congrArg Q he.symm) (t g)
    have hSig:(⟨a f,z⟩:Σ a:I,Q a)=⟨a g,t g⟩:=Sigma.ext he (cast_heq _ _)
    have hCoord:=congrArg (fun q:Σ a:I,Q a=>p (.prime q.1 q.2)) hSig
    have hReadz:p (.prime (a f) z)=g.val:=hCoord.trans (hRead g)
    have h1:p (.prime (a f) (t f))∈F:=(hRead f).symm▸f.property
    have h2:p (.prime (a f) z)∈F:=hReadz.symm▸g.property
    have hz:=hNoPair (a f) (t f) z h1 h2
    apply Subtype.ext
    exact (hRead f).symm.trans ((congrArg (fun v=>p (.prime (a f) v)) hz).trans hReadz)
  let A:Finset I:=univ.image a
  let e:F≃A:=Equiv.ofBijective (fun q:F=>⟨a q,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun q r he=>ha (congrArg Subtype.val he),by
      intro j
      obtain ⟨q,_,he⟩:=mem_image.mp j.property
      exact ⟨q,Subtype.ext he⟩⟩
  let tuple (i:A):Q i.val:=
    cast (congrArg Q (congrArg Subtype.val (e.apply_symm_apply i))) (t (e.symm i))
  have hTuple (i:A):p (.prime i.val (tuple i))=(e.symm i).val:=by
    have he:a (e.symm i)=i.val:=congrArg Subtype.val (e.apply_symm_apply i)
    have hh:(⟨a (e.symm i),t (e.symm i)⟩:Σ a:I,Q a)=⟨i.val,tuple i⟩:=
      Sigma.ext he (cast_heq _ _).symm
    exact (congrArg (fun z:Σ a:I,Q a=>p (.prime z.1 z.2)) hh).symm.trans (hRead (e.symm i))
  have hAcard:A.card=F.card:=by
    unfold A
    rw [card_image_of_injective _ ha,card_univ,Fintype.card_coe]
  have hLargeA:(patternLargeBins large A).Nonempty:=by
    obtain ⟨j,s,hs⟩:=hLarge
    let z:F:=⟨p (.prime (large j) s),hs⟩
    have he:p (.prime (a z) (t z))=p (.prime (large j) s):=hRead z
    have hh:=hp he
    have ha':a z=large j:=by injection hh
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,ha' ▸ mem_image_of_mem a (mem_univ z)⟩⟩
  have hProd:(∏ i:A,p (.prime i.val (tuple i)))=∏ q∈F,q := by
    simp_rw [hTuple]
    have he:=Fintype.prod_equiv e.symm (fun i:A=>(e.symm i).val) (fun q:F=>q.val) (fun _=>rfl)
    rw [univ_eq_attach F] at he
    exact he.trans (Finset.prod_attach F (fun q:ℕ=>q))
  have hD:n=supplySmallPart Y n*(∏ q∈F,q):=supply_factor_split hn hSquare
  have hSup : (∏ i∈A,(u i:ℝ))≤(1+θ)^h*(∏ q∈F,(q:ℝ)) := by
    rw [←prod_attach A,←univ_eq_attach A]
    calc
      _ ≤ ∏ i:A,(1+θ)*(p (.prime i.val (tuple i)):ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _;positivity
        · intro i _
          exact hu _ _
      _ = (1+θ)^A.card*(∏ i:A,(p (.prime i.val (tuple i)):ℝ)) := by rw [prod_mul_distrib];simp
      _ ≤ _ := by
        have hprodR:(∏ i:A,(p (.prime i.val (tuple i)):ℝ))=∏ q∈F,(q:ℝ):=by
          simpa only [Nat.cast_prod] using congrArg (fun z:ℕ=>(z:ℝ)) hProd
        rw [hprodR]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (hAcard.trans_le hLength)) (by positivity)
  have hD0:0<supplySmallPart Y n:=supplySmallPart_pos Y n
  have hPerm : (supplySmallPart Y n)*(∏ i∈A,u i)≤x := by
    have hD_R:(n:ℝ)=(supplySmallPart Y n:ℝ)*(∏ q∈F,(q:ℝ)):=by
      simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun z:ℕ=>(z:ℝ)) hD
    have hh:=mul_le_mul_of_nonneg_left hSup (show 0<(supplySmallPart Y n:ℝ) by exact_mod_cast hD0).le
    have he:(supplySmallPart Y n:ℝ)*((1+θ)^h*(∏ q∈F,(q:ℝ)))=(n:ℝ)*(1+θ)^h:=by rw [hD_R];ring
    rw [he] at hh
    exact_mod_cast hh.trans hMargin
  have hProdX: (∏ i∈A,u i)≤x:=by
    have hh:=Nat.mul_le_mul_right (∏ i∈A,u i) hD0
    exact (by simpa using hh : (∏ i∈A,u i)≤supplySmallPart Y n*(∏ i∈A,u i)).trans hPerm
  let ty:ConstructionType large u x:=⟨A,hLargeA,hProdX⟩
  let key:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x):=⟨ty,tuple⟩
  have hKey:supplyTupleValue p key=∏ q∈F,q:=by
    rw [supplyTupleValue_eq_product]
    exact hProd
  have hU0:0<∏ i∈A,u i:=prod_pos (fun i hi=>by
    obtain ⟨z,_,rfl⟩:=mem_image.mp hi
    exact (hPrime (.prime (a z) (t z))).pos.trans_le (hUpper (a z) (t z)))
  have hd: supplySmallPart Y n∈actualPatternMultipliers Y H ty:=by
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨hD0,le_min hSmallH ((Nat.le_div_iff_mul_le hU0).mpr hPerm)⟩,hSmallD⟩
  let z:SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H:=⟨key,⟨supplySmallPart Y n,hd⟩⟩
  refine mem_image.mpr ⟨z,mem_univ _,?_⟩
  change supplyTupleValue p key*supplySmallPart Y n=n
  rw [hKey,mul_comm]
  exact hD.symm

end Erdos1189
