module
public import SharpSparseBases.AlgorithmTwoDirectTrials
public import SharpSparseBases.UnweightedLegal
import Mathlib.Tactic

/-! Every local direct trial used in the sharp asymptotic proof is genuinely
in the same integer-threshold enumeration as the finite-50 program. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Real
open Filter Topology
variable {R r N:ℕ}

theorem ceilScan {X A:Type} [DecidableEq X] [DecidableEq A]
    (cover:X→Finset A) (q:ℚ) (xs:List X) (s:Finset X) :
    greedyRowScan cover q xs s=greedyRowScan cover ((⌈q⌉₊:ℕ):ℚ) xs s := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [greedyRowScan]
    simp only [←Nat.ceil_le,Nat.ceil_natCast]
    split <;> apply ih

theorem sampleTrial_general (T:TwoTable R r N) (hN:0<N) (hR:0<R)
    (k b:ℕ) (hk:2≤k) (hkb:k≤b) (hbr:b≤r) (δ:ℚ) (hδ:0<δ) (hδ':δ<1)
    (C:ℝ) (hC:0<C) (hC2:C≤2)
    (hmoment:∀ a:Fin r,uniformMean (fun s : UnweightedSample TwoZ (Fin N) (0+b)=>
      (totalMarkedCount (k:=k) T a s)^2)≤
      C*((R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k))^2) :
    ∃ x∈directSampleTrials T,0<x.marks.card ∧
      (x.cost:ℝ)≤(x.marks.card:ℝ)*(1/((1-(δ:ℝ))*k)+b/((δ:ℝ)^2*r/2)) := by
  obtain ⟨w,rows,hdir,hcov,hcost⟩:=directTwoCandidate_correct hN hR k b
    (by omega) hkb (hkb.trans hbr) T δ hδ hδ' C hC (by intro a;convert hmoment a using 2)
  unfold directTwoCandidate at hdir
  cases hs:selectedTwoSample T (twoInitialWeight T k b) k b with
  | none=>simp [hs] at hdir
  | some w'=>
    simp [hs] at hdir
    obtain ⟨he,hr⟩:=hdir
    subst w'
    let t:ℕ:=⌈(1-δ)*(k:ℚ)⌉₊
    have hq:0<(1-δ)*(k:ℚ):=by positivity
    have ht:0<t:=by
      have hh:=Nat.le_ceil ((1-δ)*(k:ℚ))
      have hpos:0<(t:ℚ):=hq.trans_le hh
      exact_mod_cast hpos
    have htk:t≤k:=Nat.ceil_le.mpr (by nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg k)])
    let cols:=Finset.univ.image w
    let B:=twoBox rows cols
    let x:TwoTrial R r N:=⟨B,coveredRows (twoRowCover T w) rows,gridBoxCost (fun _=>1) 1 B⟩
    have hx:directSampleTrial T k b t=some x:=by
      have hr':selectRows (twoRowCover T w) (t:ℚ)=rows := by
        unfold selectRows at hr ⊢
        rw [←ceilScan]
        exact hr
      simp [directSampleTrial,hs,hr',x,B,cols]
    have he:coveredRows (twoRowCover T w) rows=x.marks:=rfl
    rw [he] at hcov hcost
    have hd:0<(δ:ℝ):=by exact_mod_cast hδ
    have hd':(δ:ℝ)<1:=by exact_mod_cast hδ'
    have hrp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
    have hθ:0<(δ:ℝ)^2*r/2:=by positivity
    have hlow:(δ:ℝ)^2*r/2≤(x.marks.card:ℝ):=(div_le_div_of_nonneg_left (by positivity) hC hC2).trans hcov
    have hpos:0<(x.marks.card:ℝ):=hθ.trans_le hlow
    have hrcost:(rows.card:ℝ)≤(x.marks.card:ℝ)/((1-(δ:ℝ))*k):=
      (le_div_iff₀ (by positivity)).mpr hcost
    have hCcard:cols.card≤b:=Finset.card_image_le.trans (by simp)
    have hcol:(cols.card:ℝ)≤(x.marks.card:ℝ)*(b/((δ:ℝ)^2*r/2)):=by
      have hh:=mul_le_mul_of_nonneg_right hlow (show 0≤(b:ℝ)/((δ:ℝ)^2*r/2) by positivity)
      have hE:((δ:ℝ)^2*r/2)*(b/((δ:ℝ)^2*r/2))=b:=by field_simp [hθ.ne']
      rw [hE] at hh
      exact (by exact_mod_cast hCcard : (cols.card:ℝ)≤b).trans hh
    refine ⟨x,directSampleTrials_mem T hk hkb hbr ht htk x hx,by exact_mod_cast hpos,?_⟩
    have hc:(x.cost:ℝ)=(rows.card:ℝ)+cols.card:=by simp [x,B,twoBox,gridBoxCost]
    rw [hc,mul_add]
    exact add_le_add (by simpa [div_eq_mul_inv] using hrcost) hcol

theorem directLocalStep (T:TwoTable N r N) (hN:0<N) (k b S s:ℕ)
    (hk:2≤k) (hkb:k≤b) (hbr:b≤r)
    (H:ℝ) (hH:0<H) (δ:ℚ) (hδ:0<δ) (hδ':δ<1)
    (hC:0<unweightedMomentC N r N 0 b k S 1 H) (hC2:unweightedMomentC N r N 0 b k S 1 H≤2)
    (hs:0<s) (hsS:(s:ℝ)≤(S:ℝ)*H/(2*r)) (budget:ℝ)
    (hpivot:4/H*((s:ℝ)+(r:ℝ)/s)≤budget)
    (hgreedy:1/((1-(δ:ℝ))*k)+b/((δ:ℝ)^2*r/2)≤budget)
    (x0:Fin N) :
    ∃ t∈directTrials T x0,0<t.marks.card ∧ (t.cost:ℝ)≤budget*(t.marks.card:ℝ) := by
  classical
  have hrp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  by_cases hi:∃ x:Fin N,S≤(Finset.univ.filter fun y:Fin N=>y≠x ∧ H<overlapTotal T x y).card
  · obtain ⟨x,hx⟩:=hi
    let neigh:=Finset.univ.filter fun y:Fin N=>y≠x ∧ H<overlapTotal T x y
    have hmax:neigh.card≤N-1:=by
      have hh:neigh⊆(Finset.univ:Finset (Fin N)).erase x:=by
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,Finset.mem_univ _⟩
      exact (Finset.card_le_card hh).trans (by simp)
    have hSpos:0<S:=by
      by_contra! h
      have he:S=0:=by omega
      rw [he, Nat.cast_zero,zero_mul,zero_div] at hsS
      exact (not_le_of_gt (show (0:ℝ)<s by exact_mod_cast hs)) hsS
    obtain ⟨ns,hsub,hcard⟩:=Finset.exists_subset_card_eq hx
    have hne:∀ y∈ns,y≠x:=fun y hy=>(Finset.mem_filter.mp (hsub hy)).2.1
    have hgood:∀y∈ns,H<overlapTotal T x y:=fun y hy=>(Finset.mem_filter.mp (hsub hy)).2.2
    -- The actual pivot helper accepts the full neighborhood and s≤N−1.
    have hHR:H≤r:=by
      obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<ns.card by omega)
      have hm:=hgood y hy
      have hb:overlapTotal T x y≤r:=by
        rw [direct_overlap]
        have hh := Finset.card_le_card (Finset.inter_subset_left :
          rawPivotColumns (MarkedCells (solvedGrid T)) x emptyMiddle ∩ rawPivotColumns (MarkedCells (solvedGrid T)) y emptyMiddle ⊆ _)
        rw [solved_pivotColumns,card_rowOutputs,Fintype.card_fin] at hh
        unfold pivotIntersection
        rw [solved_pivotColumns]
        exact_mod_cast hh
      exact hm.le.trans hb
    have hsN:s≤N-1:=by
      have hs':(s:ℝ)≤S:=hsS.trans (by
        apply (div_le_iff₀ (by positivity : 0<2*(r:ℝ))).mpr
        nlinarith [mul_le_mul_of_nonneg_left hHR (Nat.cast_nonneg S)])
      exact (by exact_mod_cast hs' : s≤S).trans (hx.trans hmax)
    have hsS' : s≤S:=by
      have hh:(s:ℝ)≤S:=hsS.trans (by
        apply (div_le_iff₀ (by positivity : 0<2*(r:ℝ))).mpr
        nlinarith [mul_le_mul_of_nonneg_left hHR (Nat.cast_nonneg S)])
      exact_mod_cast hh
    obtain ⟨ns',hsub',hcard'⟩:=Finset.exists_subset_card_eq (show s≤ns.card by omega)
    obtain ⟨t,ht,hpos,hc⟩:=deterministicPivot_good T H hH x s hs hsN ns' hcard'
      (fun y hy=>hne y (hsub' hy)) (fun y hy=>hgood y (hsub' hy))
    exact ⟨t,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht))),Finset.card_pos.mpr hpos,
      hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hpivot (Nat.cast_nonneg t.marks.card))⟩
  · have hlow:∀ x:Fin N,(Finset.univ.filter fun y:Fin N=>y≠x ∧ H<overlapTotal T x y).card<S := by
      intro x
      exact Nat.lt_of_not_ge (fun h=>hi ⟨x,h⟩)
    let _ : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
    let _ : Nonempty (Fin r):=⟨⟨0,by omega⟩⟩
    have hm:∀ a:Fin r,uniformMean (fun z:UnweightedSample TwoZ (Fin N) (0+b)=>
      (totalMarkedCount (k:=k) T a z)^2)≤unweightedMomentC N r N 0 b k S 1 H*
        ((N:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k))^2 := by
      intro a
      have hh:=markedSecondMoment_verified T a (show 0<k by omega) hkb
        (by simpa using hkb.trans hbr) (by rw [Fintype.card_fin];omega) 1 H S (by norm_num) (fun i=>Fin.elim0 i) hlow
      rw [twoMarkedMean_congr T a k (0+b) b (Nat.zero_add b)]
      simpa only [unweightedMomentC,rowWitnessMean,Fintype.card_fin,Nat.zero_add,pow_one] using hh
    obtain ⟨t,ht,hpos,hc⟩:=sampleTrial_general T hN hN k b hk hkb hbr δ hδ hδ'
      _ hC hC2 hm
    exact ⟨t,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))),hpos,
      hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hgreedy (Nat.cast_nonneg t.marks.card))⟩

end SharpSparseBases.Algorithm
