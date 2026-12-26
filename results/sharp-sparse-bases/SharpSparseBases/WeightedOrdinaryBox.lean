module
public import SharpSparseBases.WeightedActualOrdinary
public import SharpSparseBases.WeightedCostEnvelope
public import SharpSparseBases.WeightedCoverAssembly
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WeightedGreedy

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases
open WeightedMarked WeightedGreedy WeightedAsymptotic
namespace WeightedAsymptotic.Parameters
variable {d N:ℕ} (P:Parameters d)
variable {X C:Type} {Z:Fin d→Type}
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [∀i,DecidableEq (Z i)]

omit [Fintype X] in
/-- The drawn last list and intermediate lists are literal finite box sides;
repeated positions only reduce the paid distinct-column count. -/
theorem greedy_grid_box {b:Fin d→ℕ} {last:ℕ} {E:C→Finset (GridCell X (Fin N) Z)}
    {F:Finset (GridCell X (Fin N) Z)} {g:GridDraw Z b}
    (G:RetainedGrid F g) (S:Finset X) (Y:Sample N last) (rows:Finset ↥S)
    (W:Fin (d+1)→ℝ) (hW:∀i,0≤W i) :
    let U := coveredRows (fun x=>rowCover (GridRowColumns G x.val) (retainedRowMarks E G x.val) Y) rows
    ∃ B:GridBox X (Fin N) Z,B.covers E U ∧
      B.cost W≤(rows.card:ℝ)+(∑ i:Fin d,W i.castSucc*b i)+W (Fin.last d)*last := by
  classical
  let U := coveredRows (fun x=>rowCover (GridRowColumns G x.val) (retainedRowMarks E G x.val) Y) rows
  let B : GridBox X (Fin N) Z := ⟨rows.image Subtype.val,fun i=>Finset.univ.image (g i),Finset.univ.image Y⟩
  refine ⟨B,?_,?_⟩
  · intro c hc
    unfold coveredRows at hc
    obtain ⟨x,hx,hc⟩:=Finset.mem_biUnion.mp hc
    unfold rowCover at hc
    obtain ⟨j,hj,hc⟩:=Finset.mem_biUnion.mp hc
    have hm : Y j∈GridMarkedColumns E G x.val c := (Finset.mem_filter.mp hc).2
    obtain ⟨p,hp,hpy⟩:=Finset.mem_image.mp hm
    have he := (Finset.mem_filter.mp hp).2
    refine ⟨(x.val,gridValue g p.1,Y j),?_,?_,?_,?_⟩
    · rw [←hpy];exact he
    · exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    · intro i;exact Finset.mem_image.mpr ⟨p.1 i,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · have hr : ((rows.image Subtype.val).card:ℝ)≤rows.card := by exact_mod_cast Finset.card_image_le
    have hlast : ((Finset.univ.image Y).card:ℝ)≤last := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have hmid (i:Fin d) : ((Finset.univ.image (g i)).card:ℝ)≤b i := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    unfold GridBox.cost B
    linarith [Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin d))) (fun i _=>mul_le_mul_of_nonneg_left (hmid i) (hW i.castSucc)),
      mul_le_mul_of_nonneg_left hlast (hW (Fin.last d))]

theorem actual_list_price (n:ℕ) (hL:0<P.L n) (hr:0<P.r n) (hP:0<P.loss n)
    (hW:∀i,0<P.W i n) :
    (∑ i:Fin d,P.W i.castSucc n*P.b i.castSucc n)+P.W (Fin.last d) n*P.b (Fin.last d) n
      ≤ ((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4) := by
  rw [←Fin.sum_univ_castSucc (fun i:Fin (d+1)=>P.W i n*(P.b i n:ℝ))]
  have hh (i:Fin (d+1)) : P.W i n*(P.b i n:ℝ)≤P.r n/(P.L n*(P.loss n)^4) := by
    have hp : 0<P.rawList i n := by unfold rawList; exact div_pos hr (mul_pos (mul_pos hL (hW i)) (pow_pos hP 4))
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (hW i).le).trans_eq ?_
    unfold rawList
    field_simp [(hW i).ne',hL.ne',hP.ne']
  calc
    _ ≤ ∑ _i:Fin (d+1),P.r n/(P.L n*(P.loss n)^4) := Finset.sum_le_sum fun i _=>hh i
    _ = _ := by simp;ring


/-- The complete ordinary branch produces a genuine marked box at the
source parameter charge. -/
theorem actual_ordinary_box (ε η:ℝ) (n:ℕ) (hε:0<ε) (hε':ε<1) (hη:0<η)
    {R0:ℕ→ℝ} (he:P.OrdinaryEnvelope R0 ε n)
    (hRN:0<R0 n) (hP:0<P.loss n) (hN:0<N) (hNval:(N:ℝ)=P.N n)
    (hL:0<P.L n) (hJ:0<P.J n) (hstep:P.J n≤P.stepLog n)
    (hW:∀i,0<P.W i n)
    (hrowprice:1/((1-ε)*P.g n*(P.k ε n:ℝ))≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)
    (hlistprice:((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(32*(P.loss n)^2)))
    {E:C→Finset (GridCell X (Fin N) Z)} (hLat:PartialGridLatin E)
    {F:Finset (GridCell X (Fin N) Z)} (hF:F⊆MarkedCells E)
    {g:GridDraw Z (fun i=>P.b i.castSucc n)}
    (G:RetainedGrid F g) (S:Finset X)
    (hr:(Fintype.card C:ℝ)=P.r n) (hr0:0<Fintype.card C)
    (hS:R0 n≤(S.card:ℝ)) (hclass:F⊆dyadicClass E (P.v n))
    (htrim:∀x∈S,(GridRowColumns G x).card=P.T0 n)
    (Bad:↥S→Finset ↥S) (hbad:∀x,(Bad x).card≤P.exceptional ε n+1)
    (hinter:∀x y,y∉Bad x→((GridRowColumns G x.val∩GridRowColumns G y.val).card:ℝ)≤P.T0 n*P.delta ε n) :
    ∃ U:Finset C,∃ B:GridBox X (Fin N) Z,0<U.card ∧ B.covers E U ∧
      B.cost (fun i=>P.W i n)≤
        ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n*U.card := by
  classical
  obtain ⟨Y,rows,hpos,hrows,hcov⟩ := P.actual_ordinary_greedy ε n hε hε' he hRN hP hN hNval
    hLat hF G S hr hr0 hS hclass htrim Bad hbad hinter
  let U := coveredRows (fun x=>rowCover (GridRowColumns G x.val) (retainedRowMarks E G x.val) Y) rows
  obtain ⟨B,hB,hcost⟩:=greedy_grid_box (E:=E) G S Y rows (fun i=>P.W i n) (fun i=>(hW i).le)
  refine ⟨U,B,hpos,hB,?_⟩
  have hrp : 0<P.r n := by rw [←hr];positivity
  have hp : 0<(1-ε)*P.g n*(P.k ε n:ℝ) := by
    have hk:=he.1
    have hg:0<P.g n := by unfold Parameters.g;positivity
    positivity
  have hrow : (rows.card:ℝ)≤(1/((1-ε)*P.g n*(P.k ε n:ℝ)))*U.card := by
    have hh := (le_div_iff₀ hp).mpr hrows
    convert hh using 1
    ring
  have hrow' := hrow.trans (mul_le_mul_of_nonneg_right hrowprice (Nat.cast_nonneg U.card))
  have hlists := P.actual_list_price n hL hrp hP hW
  have hlist' := (hlists.trans hlistprice).trans
    (mul_le_mul_of_nonneg_left hcov (show 0≤η*P.J n/P.L n by positivity))
  have hlist'' := hlist'.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hη.le) hL.le) (Nat.cast_nonneg U.card))
  change (rows.card:ℝ)+(∑ i:Fin d,P.W i.castSucc n*P.b i.castSucc n)+P.W (Fin.last d) n*P.b (Fin.last d) n ≥ B.cost (fun i=>P.W i n) at hcost
  change _≤η*P.stepLog n/P.L n*(U.card:ℝ) at hlist''
  refine hcost.trans ?_
  calc
    _ ≤ ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)*U.card+
      η*P.stepLog n/P.L n*U.card := by linarith only [hrow',hlist'']
    _ = _ := by ring

end WeightedAsymptotic.Parameters
end SharpSparseBases
