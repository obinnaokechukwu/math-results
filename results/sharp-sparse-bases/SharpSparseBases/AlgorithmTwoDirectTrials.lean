module
public import SharpSparseBases.AlgorithmTwoGuarantee
public import SharpSparseBases.AlgorithmPivotComplete
public import SharpSparseBases.FiniteFiftyVerified
public import SharpSparseBases.SolvedGridBridge
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! Actual enumeration of the direct two-factor source candidates, without
the weighted thinning. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open Real

variable {N R r : ℕ}
abbrev TwoZ := FiniteFifty.EmptyMiddle.{0}
abbrev TwoTable (R r N : ℕ) := SolvedTable (Fin R) (Fin r) TwoZ (Fin N)
abbrev TwoBox (R N : ℕ) := GridBox R N TwoZ
abbrev TwoTrial (R r N : ℕ) := Trial (Fin r) (TwoBox R N)

def twoBox (rows : Finset (Fin R)) (cols : Finset (Fin N)) : TwoBox R N :=
  ⟨rows,fun i=>Fin.elim0 i,cols⟩

/-- Actual sample, followed by an integer threshold greedy row scan. -/
def directSampleTrial (T : TwoTable R r N) (k b t : ℕ) : Option (TwoTrial R r N) := do
  let w ← selectedTwoSample T (twoInitialWeight T k b) k b
  let rows:=selectRows (twoRowCover T w) (t:ℚ)
  let cols:=Finset.univ.image w
  let B:=twoBox rows cols
  pure ⟨B,coveredRows (twoRowCover T w) rows,gridBoxCost (fun _=>1) 1 B⟩

def directSampleTrials (T : TwoTable R r N) : List (TwoTrial R r N) :=
  (List.range r).flatMap fun b0=>
    let b:=b0+1
    (List.range b).flatMap fun k0=>
      let k:=k0+1
      if k<2 then [] else
        (List.range k).filterMap fun t=>directSampleTrial T k b (t+1)

theorem directSampleTrials_mem (T : TwoTable R r N) {k b t : ℕ}
    (hk:2≤k) (hkb:k≤b) (hbr:b≤r) (ht:0<t) (htk:t≤k)
    (x:TwoTrial R r N) (hx:directSampleTrial T k b t=some x) :
    x∈directSampleTrials T := by
  unfold directSampleTrials
  refine List.mem_flatMap.mpr ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  simp only [show b-1+1=b by omega]
  refine List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩
  simp only [show k-1+1=k by omega,ite_eq_right (not_lt.mpr hk)]
  exact List.mem_filterMap.mpr ⟨t-1,List.mem_range.mpr (by omega),by simpa [show t-1+1=t by omega] using hx⟩

/-- The integer scan threshold ceil(k/2) is exactly the half-k scan on
integer gains, including odd k. -/
theorem halfThreshold (k n : ℕ) : (k:ℚ)/2≤n ↔ (((k+1)/2:ℕ):ℚ)≤n := by
  have he:(k:ℚ)/2≤n ↔ k≤2*n := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show (k:ℚ)≤(n:ℚ)*2 ↔ (k:ℚ)≤2*n by rw [mul_comm])
  rw [he]
  exact_mod_cast (show k≤2*n ↔ (k+1)/2≤n by omega)

theorem halfScan {X A : Type} [DecidableEq X] [DecidableEq A]
    (cover : X→Finset A) (k : ℕ) (xs : List X) (s : Finset X) :
    greedyRowScan cover ((k:ℚ)/2) xs s=greedyRowScan cover (((k+1)/2:ℕ):ℚ) xs s := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    simp only [greedyRowScan]
    simp only [halfThreshold]
    split <;> apply ih

theorem halfRows (cover : Fin R→Finset (Fin r)) (k : ℕ) :
    selectRows cover ((1-(1/2:ℚ))*k)=selectRows cover (((k+1)/2:ℕ):ℚ) := by
  unfold selectRows
  rw [show (1-(1/2:ℚ))*k=(k:ℚ)/2 by ring]
  exact halfScan cover k _ _

theorem pairCover_twoRows (T : TwoTable R r N) {b:ℕ} (w : Fin b→Fin N)
    (rows : Finset (Fin R)) :
    coveredRows (twoRowCover T w) rows=FiniteFifty.pairCover T rows (Finset.univ.image w) := by
  classical
  ext a
  rw [FiniteFifty.mem_pairCover]
  constructor
  · intro ha
    obtain ⟨x,hx,hax⟩:=Finset.mem_biUnion.mp ha
    have hh:= (Finset.mem_filter.mp hax).2
    change (List.ofFn w).contains (T.F x a emptyMiddle)=true at hh
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp (List.contains_iff_mem.mp hh)
    exact ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩⟩
  · rintro ⟨x,hx,ha⟩
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp ha
    refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact List.contains_iff_mem.mpr (List.mem_ofFn.mpr ⟨i,hi⟩)

theorem twoMarkedMean_congr (T : TwoTable R r N) (a:Fin r) (k b b':ℕ) (h:b=b') :
    uniformMean (fun z:UnweightedSample TwoZ (Fin N) b=>(totalMarkedCount (k:=k) T a z)^2)=
      uniformMean (fun z:UnweightedSample TwoZ (Fin N) b'=>(totalMarkedCount (k:=k) T a z)^2) := by
  subst b'
  rfl

theorem sampleTrial_good (T : TwoTable R r N) (hN:0<N) (hR:0<R)
    (k b:ℕ) (hk:2≤k) (hkb:k≤b) (hbr:b≤r)
    (hmoment:∀ a:Fin r,uniformMean (fun s : UnweightedSample TwoZ (Fin N) (0+b)=>
      (totalMarkedCount (k:=k) T a s)^2)≤
      (6/5:ℝ)*((R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k))^2) :
    ∃ x∈directSampleTrials T, 0<x.marks.card ∧
      (r:ℝ)≤5*x.marks.card ∧ (x.cost:ℝ)≤2*(x.marks.card:ℝ)/k+b := by
  obtain ⟨w,rows,hdir,hcov,hcost⟩:=directTwoCandidate_correct hN hR k b
    (by omega) hkb (hkb.trans hbr) T (1/2) (by norm_num) (by norm_num) (6/5)
    (by norm_num) (by intro a; convert hmoment a using 2)
  unfold directTwoCandidate at hdir
  cases hs:selectedTwoSample T (twoInitialWeight T k b) k b with
  | none=>simp [hs] at hdir
  | some w'=>
    simp [hs] at hdir
    obtain ⟨he,hr⟩:=hdir
    subst w'
    let t:ℕ:=(k+1)/2
    have ht:0<t:=by unfold t; omega
    have htk:t≤k:=by unfold t; omega
    let cols:=Finset.univ.image w
    let B:=twoBox rows cols
    let x:TwoTrial R r N:=⟨B,coveredRows (twoRowCover T w) rows,gridBoxCost (fun _=>1) 1 B⟩
    have hx:directSampleTrial T k b t=some x:=by
      have hr' : selectRows (twoRowCover T w) (t:ℚ)=rows := by
        change selectRows (twoRowCover T w) (((k+1)/2:ℕ):ℚ)=rows
        rw [←halfRows]
        simpa [div_eq_mul_inv] using hr
      simp [directSampleTrial,hs,hr',x,B,cols]
    have he:coveredRows (twoRowCover T w) rows=x.marks:=rfl
    rw [he] at hcov hcost
    have hCcard:cols.card≤b:=Finset.card_image_le.trans (by simp)
    have hrcost:(rows.card:ℝ)≤2*(x.marks.card:ℝ)/k:=by
      apply (le_div_iff₀ (show 0<(k:ℝ) by positivity)).mpr
      norm_num at hcost
      nlinarith
    refine ⟨x,directSampleTrials_mem T hk hkb hbr ht htk x hx,?_,?_,?_⟩
    · have hpos:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
      have hh:0<(x.marks.card:ℝ):=by norm_num at hcov; nlinarith
      exact_mod_cast hh
    · norm_num at hcov
      nlinarith
    · have hc:(x.cost:ℝ)=(rows.card:ℝ)+cols.card:=by simp [x,B,twoBox,gridBoxCost]
      rw [hc]
      exact add_le_add hrcost (by exact_mod_cast hCcard)

/-- Direct pivots use the complete solved-table restrictions, with no
thinning or multiplicity-class loss. -/
def directPivotTrials (T : TwoTable R r N) : List (TwoTrial R r N) :=
  (List.ofFn fun p:Fin R=>p).flatMap fun p=>
    (List.range (R-1)).filterMap fun s=>
      pivotCandidate (solvedGrid T) (MarkedCells (solvedGrid T)) emptyMiddle p (s+1) (fun _=>1) 1

theorem directPivotTrials_mem (T : TwoTable R r N) (p:Fin R) (s:ℕ)
    (hs:0<s) (hs':s≤R-1) (t:TwoTrial R r N)
    (ht:pivotCandidate (solvedGrid T) (MarkedCells (solvedGrid T)) emptyMiddle p s (fun _=>1) 1=some t) :
    t∈directPivotTrials T := by
  unfold directPivotTrials
  refine List.mem_flatMap.mpr ⟨p,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
  exact List.mem_filterMap.mpr ⟨s-1,List.mem_range.mpr (by omega),by simpa [show s-1+1=s by omega] using ht⟩

theorem solved_pivotColumns (T : TwoTable R r N) (x:Fin R) :
    rawPivotColumns (MarkedCells (solvedGrid T)) x emptyMiddle=rowOutputs T x emptyMiddle := by
  classical
  ext y
  simp only [rawPivotColumns,Finset.mem_filter,Finset.mem_univ,true_and,MarkedCells,
    Finset.mem_biUnion,mem_solvedGrid,rowOutputs,Finset.mem_image]
  simp [eq_comm]

theorem direct_overlap (T : TwoTable R r N) (x y:Fin R) :
    overlapTotal T x y=(pivotIntersection (MarkedCells (solvedGrid T)) emptyMiddle x y:ℝ) := by
  classical
  rw [overlapTotal_eq_inter_expectation]
  unfold pivotIntersection
  rw [solved_pivotColumns,solved_pivotColumns]
  unfold uniformMean
  simp [show (default:Tuple TwoZ)=emptyMiddle from Subsingleton.elim _ _]

theorem deterministicPivot_good (T : TwoTable R r N) (H:ℝ) (hH:0<H)
    (p:Fin R) (s:ℕ) (hs:0<s) (hs':s≤R-1) (S:Finset (Fin R))
    (hS:S.card=s) (hne:∀x∈S,x≠p) (hgood:∀x∈S,H<overlapTotal T p x) :
    ∃ t∈directPivotTrials T,t.marks.Nonempty ∧
      (t.cost:ℝ)≤(t.marks.card:ℝ)*(4/H*((s:ℝ)+(r:ℝ)/s)) := by
  have hr:(rawPivotColumns (MarkedCells (solvedGrid T)) p emptyMiddle).card≤r:=by
    rw [solved_pivotColumns,card_rowOutputs,Fintype.card_fin]
  have hg:∀x∈S,H/2≤(pivotIntersection (MarkedCells (solvedGrid T)) emptyMiddle p x:ℝ):=by
    intro x hx
    rw [←direct_overlap]
    linarith [hgood x hx]
  obtain ⟨t,ht,hpos,hcost⟩:=pivotCandidate_complete (solvedGrid T) (solvedGrid_partialLatin T)
    (MarkedCells (solvedGrid T)) (Finset.Subset.refl _) emptyMiddle p s hs hs' S hS hne
    H 1 r hH (by norm_num) hg (by exact_mod_cast hr) (fun _=>1) 1
    (fun i=>Fin.elim0 i) (by norm_num) (fun i=>Fin.elim0 i) (by norm_num)
  refine ⟨t,directPivotTrials_mem T p s hs hs' t ht,hpos,?_⟩
  simpa using hcost

def directSingleTrials (T : TwoTable R r N) (x:Fin R) : List (TwoTrial R r N) :=
  List.ofFn fun a:Fin r=>
    let B:=twoBox {x} {T.F x a emptyMiddle}
    ⟨B,{a},gridBoxCost (fun _=>1) 1 B⟩

def directTrials (T : TwoTable R r N) (x:Fin R) : List (TwoTrial R r N) :=
  directSampleTrials T++directPivotTrials T++directSingleTrials T x

theorem directTrials_nonempty_mark (T : TwoTable R r N) (x:Fin R) (a:Fin r) :
    ∃ t∈directTrials T x,a∈t.marks := by
  let B:=twoBox {x} {T.F x a emptyMiddle}
  let t:TwoTrial R r N:=⟨B,{a},gridBoxCost (fun _=>1) 1 B⟩
  refine ⟨t,?_,by simp [t]⟩
  unfold directTrials directSingleTrials
  exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨a,rfl⟩))

/-- The finite-50 local bound is achieved by an actual enumerated
deterministic direct trial, not by an abstract existence oracle. -/
theorem directFiniteStep (T : TwoTable N r N) (hN:3≤N)
    (L:ℝ) (hL:250≤L) (hNL:(N:ℝ)=exp L)
    (hrlo:exp (L/2)/L<(r:ℝ)) (hrhi:(r:ℝ)≤exp (L/2)) (x0:Fin N) :
    ∃ t∈directTrials T x0,0<t.marks.card ∧
      (t.cost:ℝ)≤(33*log L/L)*(t.marks.card:ℝ) := by
  classical
  let k:=FiniteFifty.kParam L
  let b:=FiniteFifty.bParam L r
  let H:=FiniteFifty.HParam L r
  let P:=FiniteFifty.SParam L
  let s:=FiniteFifty.sParam L r
  obtain ⟨hk3,_,_,hkb,hbr,_⟩:=FiniteFifty.parameters_legal hL hrlo hrhi
  have hLpos:0<L:=by linarith
  have hk:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hrp : 0<(r:ℝ):=(div_pos (exp_pos _) hLpos).trans hrlo
  have hH:0<H:=by unfold H FiniteFifty.HParam; positivity
  have hcost:2/(k:ℝ)+5/L≤33*log L/L:=(FiniteFifty.cost_ratio_and_finish hL hrlo hrhi).1
  by_cases hi:∃ p:Fin N,P≤(Finset.univ.filter fun y:Fin N=>y≠p ∧ H<overlapTotal T p y).card
  · obtain ⟨p,hp⟩:=hi
    let neigh:=Finset.univ.filter fun y:Fin N=>y≠p ∧ H<overlapTotal T p y
    obtain ⟨hs,hsP,_,hrow,hcol⟩:=FiniteFifty.pivot_parameters hL hrlo hrhi
    have hs':s≤neigh.card:=hsP.trans hp
    obtain ⟨S,hsub,hcard⟩:=Finset.exists_subset_card_eq hs'
    have hne:∀y∈S,y≠p:=fun y hy=>(Finset.mem_filter.mp (hsub hy)).2.1
    have hgood:∀y∈S,H<overlapTotal T p y:=fun y hy=>(Finset.mem_filter.mp (hsub hy)).2.2
    have hmax:neigh.card≤N-1:=by
      have hh:neigh⊆(Finset.univ:Finset (Fin N)).erase p:=by
        intro y hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1,Finset.mem_univ _⟩
      exact (Finset.card_le_card hh).trans (by simp)
    obtain ⟨t,ht,hpos,hc⟩:=deterministicPivot_good T H hH p s (by omega) (hs'.trans hmax) S hcard hne hgood
    refine ⟨t,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht))),Finset.card_pos.mpr hpos,?_⟩
    have hratio : 4/H*((s:ℝ)+(r:ℝ)/s)≤33*log L/L := by
      rw [show 4/H*((s:ℝ)+(r:ℝ)/s)=4*(s:ℝ)/H+4*(r:ℝ)/(H*s) by ring]
      have hh:4*(s:ℝ)/H+4*(r:ℝ)/(H*s)≤1/(2*k)+1/(2*k):=add_le_add hrow hcol
      have hh':1/(2*(k:ℝ))+1/(2*k)≤2/k+5/L:=by
        rw [show 1/(2*(k:ℝ))+1/(2*k)=1/k by ring]
        exact (div_le_div_of_nonneg_right (by norm_num) hk.le).trans (le_add_of_nonneg_right (by positivity))
      exact hh.trans (hh'.trans hcost)
    exact hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg t.marks.card))
  · have hlow : ∀ p:Fin N, (Finset.univ.filter fun y:Fin N=>y≠p ∧ H<overlapTotal T p y).card<P := by
      intro p
      exact Nat.lt_of_not_ge (fun hp=>hi ⟨p,hp⟩)
    have hNpos:0<N:=by omega
    let _ : Nonempty (Fin N):=⟨⟨0,hNpos⟩⟩
    have hrpos:0<r:=by
      have hp:0<(r:ℝ):=(div_pos (exp_pos _) hLpos).trans hrlo
      exact_mod_cast hp
    have hmuBound:=FiniteFifty.momentC_parameter_bound hL hrlo hrhi
    have hM:∀ a:Fin r,uniformMean (fun z : UnweightedSample TwoZ (Fin N) (0+b)=>
      (totalMarkedCount (k:=k) T a z)^2)≤
      (6/5:ℝ)*((N:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k))^2 := by
      intro a
      have hh:=FiniteFifty.finite50_moment_of_pairs T L hL
        (by simpa using hNL) (by simpa using hNL)
        (by simpa using hrlo) (by simpa using hrhi) (by simpa [H,P] using hlow) a
      have hcard : Fintype.card (Fin r)=r := Fintype.card_fin r
      have hkb' : k≤FiniteFifty.bParam L (Fintype.card (Fin r)) := by rwa [hcard]
      have hh' := hh (by
          intro x y hxy hH'
          have ho:=unweighted_ordinary_pair T x y hxy a (show 0<k by omega)
            hkb' (by rw [hcard];exact hkb.trans hbr) (by rw [hcard];omega)
            1 (FiniteFifty.HParam L (Fintype.card (Fin r))) (by norm_num) (fun i=>Fin.elim0 i) hH'
          simp only [overlapLoss,ite_true,Nat.zero_add,pow_one,mul_one] at ho
          simpa only [k,FiniteFifty.tauParam,FiniteFifty.thetaParam,FiniteFifty.BParam, Fintype.card_fin,hNL] using ho) (by
          intro x
          have hd:=unweighted_diagonal_bound T x a (show 0<k by omega) hkb'
            1 (by norm_num) (fun i=>Fin.elim0 i)
          simp only [overlapLoss,ite_true,Nat.zero_add,pow_one,mul_one] at hd
          simpa only [k,FiniteFifty.MParam,Fintype.card_fin,hNL,mul_div_assoc] using hd)
      have hm:uniformMean (fun z : UnweightedSample TwoZ (Fin N) b=>
        (totalMarkedCount (k:=k) T a z)^2)≤
        FiniteFifty.momentCParam L r*(FiniteFifty.muParam L r)^2 := by
        rw [twoMarkedMean_congr T a k b (FiniteFifty.bParam L (Fintype.card (Fin r))) (by rw [hcard])]
        simpa only [hcard] using hh'
      have he:FiniteFifty.muParam L r=(N:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k):=by
        rw [hNL]
        unfold FiniteFifty.muParam b k
        ring
      rw [he] at hm
      rw [twoMarkedMean_congr T a k (0+b) b (Nat.zero_add b)]
      exact hm.trans (mul_le_mul_of_nonneg_right hmuBound.le (sq_nonneg _))
    obtain ⟨t,ht,hpos,hr5,hc⟩:=sampleTrial_good T hNpos hNpos k b (by omega) hkb hbr hM
    have hb:(b:ℝ)≤r/L:=Nat.floor_le (by positivity)
    have hc' :(t.cost:ℝ)≤(2/k+5/L)*(t.marks.card:ℝ) := by
      have hbc:(b:ℝ)≤5*(t.marks.card:ℝ)/L:=hb.trans (div_le_div_of_nonneg_right hr5 hLpos.le)
      calc
        _ ≤ 2*(t.marks.card:ℝ)/k+b:=hc
        _ ≤ 2*(t.marks.card:ℝ)/k+5*(t.marks.card:ℝ)/L:=by linarith
        _ = _:=by ring
    refine ⟨t,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))),hpos,?_⟩
    exact hc'.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _))

theorem directSampleTrial_sound (T : TwoTable R r N) (k b t:ℕ) (x:TwoTrial R r N)
    (hx:directSampleTrial T k b t=some x) :
    x.cost=gridBoxCost (fun _=>1) 1 x.box ∧ x.marks⊆FiniteFifty.pairCover T x.box.rows x.box.last := by
  unfold directSampleTrial at hx
  cases hs:selectedTwoSample T (twoInitialWeight T k b) k b with
  | none=>simp [hs] at hx
  | some w=>
    simp [hs] at hx
    subst x
    exact ⟨rfl,(pairCover_twoRows T w _).le⟩

theorem directSampleTrials_sound (T : TwoTable R r N) (x:TwoTrial R r N)
    (hx:x∈directSampleTrials T) :
    x.cost=gridBoxCost (fun _=>1) 1 x.box ∧ x.marks⊆FiniteFifty.pairCover T x.box.rows x.box.last := by
  unfold directSampleTrials at hx
  obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp hx
  obtain ⟨k,_,hk⟩:=List.mem_flatMap.mp hb
  by_cases h : k+1<2
  · simp [h] at hk
  · simp only [ite_eq_right h] at hk
    obtain ⟨t,_,ht⟩:=List.mem_filterMap.mp hk
    exact directSampleTrial_sound T _ _ _ x ht

theorem directPivotTrials_sound (T : TwoTable R r N) (x:TwoTrial R r N)
    (hx:x∈directPivotTrials T) :
    x.cost=gridBoxCost (fun _=>1) 1 x.box ∧ x.marks⊆FiniteFifty.pairCover T x.box.rows x.box.last := by
  unfold directPivotTrials at hx
  obtain ⟨p,_,hp⟩:=List.mem_flatMap.mp hx
  obtain ⟨s,_,hs⟩:=List.mem_filterMap.mp hp
  obtain ⟨hc,hcov⟩:=pivotCandidate_covers (solvedGrid T) _ _ _ _ _ _ x hs
  refine ⟨hc,?_⟩
  intro a ha
  obtain ⟨u,hu,z,hz,y,hy,he⟩:=hcov a ha
  have hzz:z=emptyMiddle:=Subsingleton.elim _ _
  refine (FiniteFifty.mem_pairCover T _ _ a).mpr ⟨u,hu,?_⟩
  have hh: y=T.F u a z:=(mem_solvedGrid T a u z y).mp he
  rw [hzz] at hh
  exact hh ▸ hy

theorem directTrials_sound (T : TwoTable R r N) (x0:Fin R) (t:TwoTrial R r N)
    (ht:t∈directTrials T x0) :
    t.cost=gridBoxCost (fun _=>1) 1 t.box ∧ t.marks⊆FiniteFifty.pairCover T t.box.rows t.box.last := by
  unfold directTrials at ht
  rcases List.mem_append.mp ht with hs|hs
  · rcases List.mem_append.mp hs with h|h
    · exact directSampleTrials_sound T t h
    · exact directPivotTrials_sound T t h
  · obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hs
    refine ⟨rfl,?_⟩
    intro b hb
    simp only [Finset.mem_singleton] at hb
    subst b
    exact (FiniteFifty.mem_pairCover T _ _ a).mpr ⟨x0,by simp [twoBox],by simp [twoBox]⟩

end SharpSparseBases.Algorithm



