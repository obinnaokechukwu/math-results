module
public import Erdos1189.PatternMoment
public import Erdos1189.DistinctPrimeMoment
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- A labelled pattern is encoded by its type/copy index and the actual
small prime in each of h slots; unused slots are padding. -/
def flattenPrimeSlots {P R:Type*} {h m:ℕ} (slot:R → Fin h → Option P)
    (f:Fin m → R) : Fin (m*h) → Option P :=
  fun k=>slot (f (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem flattenPrimeSlots_support {P R:Type*} [DecidableEq P] {h m:ℕ}
    (slot:R → Fin h → Option P) (E:R → Finset P)
    (hE:∀ r q,q∈E r ↔ ∃ v,slot r v=some q) (f:Fin m → R) :
    (Finset.univ.image (flattenPrimeSlots slot f))\{none} =
      (Finset.univ.biUnion (fun i=>E (f i))).image some := by
  ext q
  cases q with
  | none => simp
  | some q =>
    simp only [Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_singleton,Option.some_ne_none,not_false_eq_true,and_true]
    constructor
    · intro h
      obtain ⟨k,hk⟩:=h
      refine ⟨q,?_,rfl⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨(finProdFinEquiv.symm k).1,Finset.mem_univ _,?_⟩
      exact (hE _ _).mpr ⟨(finProdFinEquiv.symm k).2,hk⟩
    · intro h
      obtain ⟨z,hz,hq⟩:=h
      have hzq:z=q:=Option.some.inj hq
      subst z
      obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨v,hv⟩:=(hE _ _).mp hi
      refine ⟨finProdFinEquiv (i,v),?_⟩
      simp only [flattenPrimeSlots,Equiv.symm_apply_apply]
      exact hv

/-- Physical contribution of all ordered tuples, after enlarging the
actual injectively encoded row set to all type/copy tags and slot
assignments. Restricted primes may have weight 1; there are only
logarithmically many of them, so adding them to the reciprocal sum
changes the manuscript moment only by a polylogarithmic factor. -/
theorem physical_moment_count {P R T:Type*} [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    {h m:ℕ} (slot:R → Fin h → Option P) (tag:R → T) (E:R → Finset P)
    (hE:∀ r q,q∈E r ↔ ∃ v,slot r v=some q)
    (hInj:Function.Injective (fun r:R=>(tag r,slot r)))
    (u:P → ℝ) (hu:∀ q,0≤u q) :
    (∑ f:Fin m → R,∏ q∈Finset.univ.biUnion (fun i=>E (f i)),u q) ≤
      (Fintype.card T:ℝ)^m *
      (((m*h+1:ℕ):ℝ)+(1+∑ q,u q))^(m*h) := by
  classical
  let v:Option P → ℝ:=fun q=>q.elim 1 u
  have hv:∀ q,0≤v q := by
    intro q
    cases q with
    | none => norm_num [v]
    | some q => exact hu q
  let encode:(Fin m → R) → (Fin m → T) × (Fin (m*h) → Option P) :=
    fun f=>(fun i=>tag (f i),flattenPrimeSlots slot f)
  have hencode:Function.Injective encode := by
    intro f g he
    funext i
    apply hInj
    refine Prod.ext (congrFun (congrArg Prod.fst he) i) ?_
    funext j
    have hj:=congrFun (congrArg Prod.snd he) (finProdFinEquiv (i,j))
    simpa only [encode,flattenPrimeSlots,Equiv.symm_apply_apply] using hj
  have hmass (f:Fin m → R):
      (∏ q∈Finset.univ.biUnion (fun i=>E (f i)),u q)=
        distinctPrimeMass v {none} (encode f).2 := by
    unfold distinctPrimeMass
    change _=∏ q∈(Finset.univ.image (flattenPrimeSlots slot f))\{none},v q
    rw [flattenPrimeSlots_support slot E hE,Finset.prod_image]
    · rfl
    · exact fun _ _ _ _ h=>Option.some.inj h
  let weight : ((Fin m → T) × (Fin (m*h) → Option P)) → ℝ :=
    fun z=>distinctPrimeMass v {none} z.2
  have hn (z:((Fin m → T) × (Fin (m*h) → Option P))):0≤weight z :=
    Finset.prod_nonneg (fun q _=>hv q)
  have hsum: (∑ q:Option P,v q)=1+∑ q:P,u q := by
    exact Fintype.sum_option _
  calc
    _ = ∑ f:Fin m → R,weight (encode f) :=
      Finset.sum_congr rfl (fun f _=>hmass f)
    _ = ∑ z∈Finset.univ.image encode,weight z :=
      (Finset.sum_image hencode.injOn).symm
    _ ≤ ∑ z:((Fin m → T) × (Fin (m*h) → Option P)),weight z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>hn z)
    _ = ∑ _t:Fin m → T,∑ g:Fin (m*h) → Option P,distinctPrimeMass v {none} g :=
      Fintype.sum_prod_type _
    _ = (Fintype.card T:ℝ)^m*(∑ g:Fin (m*h) → Option P,distinctPrimeMass v {none} g) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb:=distinctPrimeMoment_bound v hv (m*h+1) (m*h) {none} (by simp [Nat.add_comm])
      rw [hsum] at hb
      exact hb

end Erdos1189
