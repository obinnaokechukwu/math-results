module
public import Erdos1189.ManuscriptTableData
public import Erdos1189.ManuscriptControlIrreducible
public import Erdos1189.RichActualSupply
public import Erdos1189.SupplySmoothLoss
public import Erdos1189.PrimeBinLarge
public import Erdos1189.PrimeBinEventual
public import Erdos1189.DensitySupplyUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology Classical

private theorem reserved_chain_positive {a:ℝ} {L:List ℝ} (ha:0<a)
    (hL:ValidReservedChain a L) : ∀ d∈L,0<d := by
  induction L generalizing a with
  | nil=>simp
  | cons c L ih=>
    obtain ⟨hac,_hc,hL'⟩:=hL
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ha.trans hac
    · exact ih (ha.trans hac) hL' d hd

/-- All the actual common physical table data are simultaneously
available for all sufficiently large integer cutoffs. The prime
labels, bins, base multipliers, optional chain, original five
control blocks and full/mandatory pattern sets are literal.
In particular the irreducibility field is proved by the actual
arbitrary-reassignment control proposition. -/
theorem manuscript_table_data_eventually (ε:ℝ) (he:0<ε) :
    ∃ C:ℝ,∃ K:ConstructionParameters ε C,∃ L:List ℝ,∃ J:ℕ,
      ∀ᶠ x:ℕ in atTop,∃ P:PrimeBinParameters,
        ∃ M:ManuscriptControlLabels P (x:ℝ) K.delta K.eta L,
          Nonempty (ManuscriptTableData ε C K x L J P M) := by
  obtain ⟨C,C0,hC,hC0,hSmooth⟩:=supply_smooth_loss
  obtain ⟨K⟩:=construction_parameters_exist ε C he hC.le
  obtain ⟨hδsmall,hμsmall,_hMuAlpha,_hLamMu,_hDeltaLam,_hDeltaHalf,hμη,hh⟩:=K.eta_control
  have hδα:K.delta≤K.alpha:=by linarith [K.delta_gap,K.lam_gap,K.mu_gap,K.lam_pos,K.mu_pos,K.alpha_pos]
  have hαb:K.alpha<1/2-K.eta:=by linarith [K.alpha_gap,K.eta_small]
  have hδquarter:K.delta<1/4:=by linarith [K.eta_small]
  have hδeta:K.delta<K.eta/10:=by linarith [K.delta_gap,K.lam_gap,K.mu_gap,K.alpha_gap]
  let a₀:=3*K.delta
  let a₁:=1/2-K.eta/3
  have ha₀:0<a₀:=mul_pos (by norm_num) K.delta_pos
  have ha₁:0<a₁:=by dsimp [a₁];linarith [K.eta_small]
  obtain ⟨L,hL,hLavoid,J,hOptional⟩:=main_optional_environment K.delta {a₀,a₁} K.delta_pos hδquarter
  have hL0:∀ d∈L,a₀≠d:=by
    intro d hd he
    exact hLavoid d hd (Finset.mem_insert.mpr (Or.inl he.symm))
  have hL1:∀ d∈L,a₁≠d:=by
    intro d hd he
    exact hLavoid d hd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm)))
  have hLpos:=reserved_chain_positive K.delta_pos hL
  obtain ⟨B,hB,hBinCount⟩:=actual_bin_log_bound K
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hFloor:Tendsto (fun x:ℕ=>(⌊(x:ℝ)^K.delta⌋₊:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop K.delta_pos).comp hNat))
  have hRough:=supply_rough_o_count (fun x:ℕ=>(⌊(x:ℝ)^K.delta⌋₊:ℝ)) hFloor ε he
  have hUpper:=actual_supply_full_upper_eventually K.delta K.eta ε K.delta_pos
    (by linarith [K.delta_gap,K.lam_gap,K.mu_gap,K.alpha_gap,K.eta_small]) K.eta_pos he
  have hSupply:=rich_actual_supply_eventually ε C C0 he hC hC0 K hSmooth a₀ a₁ L ha₀ ha₁ hLpos
  have hLabels:=manuscript_control_labels_eventually K.delta K.eta (1+K.theta) K.h L
    K.delta_pos K.eta_pos K.eta_small hδeta (by linarith [K.theta_pos]) hL0 hL1
  have hLarge:=actualPrimeBin_large_eventually K.delta K.alpha (1/2-K.eta) K.theta a₀ a₁ K.h L
    K.delta_pos hδα hαb K.theta_pos hh ha₀ ha₁ hLpos
  have hCapacity:=actual_control_capacity_eventually K.delta K.eta K.mu B
    K.delta_pos K.eta_pos K.mu_pos hB hδsmall hμsmall K.eta_small
  have hRoom:=actual_table_full_room_eventually B K.delta K.lam K.mu K.h
    hB K.delta_pos K.lam_pos (by linarith [K.lam_gap,K.mu_pos]) K.h_eq
  have hOverhead:=actual_table_overhead_eventually K.delta K.eta K.mu B (ε/4) K.h
    K.delta_pos K.eta_pos K.eta_small hδsmall hμη hB (by positivity)
  have hStep:=actual_tuple_increment_bound_eventually K.delta K.eta K.delta_pos K.eta_pos K.eta_small
  have hControl:=manuscript_control_irreducible_eventually K
  refine ⟨C,K,L,J,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hSupply,hRough,hUpper,hNat.eventually hOptional,
    hNat.eventually hLabels,hNat.eventually hLarge,hNat.eventually hBinCount,
    hNat.eventually hCapacity,hNat.eventually hRoom,hNat.eventually hOverhead,
    hNat.eventually hStep,hNat.eventually hControl] with x hx hSupply hRough hUpper hOptional hLabels hLarge hBinCount hCapacity hRoom hOverhead hStep hControl
  have hxR:1<(x:ℝ):=by exact_mod_cast (show 1<x by omega)
  let P:=actualPrimeBinParameters (x:ℝ) K.delta K.alpha (1/2-K.eta) K.theta K.h
    (actualBinReserve (x:ℝ) a₀ a₁ L) hxR.le K.delta_pos hδα hαb.le K.theta_pos hh
  obtain ⟨M⟩:=hLabels P rfl rfl rfl rfl rfl
  let p:=M.labels.p
  let root:=p .root
  let s:=fun a v=>p (.code a v)
  let t:=fun i=>p (.switch i)
  let l:=retainedPrimeLevel P
  let I:=RetainedPrimeBin P
  let Q:=RetainedPrimeCode P
  let b:=(retainedLargeIndex P).card
  let large:=retainedLargeEmbedding P
  let u:=fun a:I=>rawPrimeBinEnd P a.val
  let Y:=⌊(x:ℝ)^K.delta⌋₊
  let H:=⌊(x:ℝ)^K.lam⌋₊
  let D:=⌊(x:ℝ)^K.mu⌋₊
  let c:=manuscriptCodeCounts P D
  have hn:(Fintype.card I:ℝ)≤B*Real.log (x:ℝ):=hBinCount P rfl rfl rfl
  have hbNat:b≤Fintype.card I:=by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding large
  have hb:(b:ℝ)≤B*Real.log (x:ℝ):=(by exact_mod_cast hbNat : (b:ℝ)≤Fintype.card I).trans hn
  have hbPos:0<b:=hLarge P rfl rfl rfl rfl rfl rfl rfl
  have hPrimeMem (a:I) (q:Q a):retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
    roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  have hPrimeUpper (a:I) (q:Q a):(p (.prime a q):ℝ)≤(x:ℝ)^(1/2-K.eta):=by
    change (M.labels.p (.prime a q):ℝ)≤_
    rw [M.labels.pattern]
    exact (rawPrimeBin_prime_range P a.val (hPrimeMem a q)).2.2.2
  have hBin (a:I) (q:Q a):p (.prime a q)≤u a:=by
    change M.labels.p (.prime a q)≤_
    rw [M.labels.pattern]
    exact (rawPrimeBin_end P a.val (hPrimeMem a q)).1
  have hy:∀ a q,Y<p (.prime a q):=by
    intro a q
    apply (Nat.floor_lt (by positivity)).mpr
    exact M.labels.aboveBase _
  have hTuples:=hRough (supplyTupleRoster (large:=large) (u:=u) (x:=x) p) (by
    intro n hn
    obtain ⟨h1,h2,h3⟩:=supplyTupleRoster_rough (large:=large) (u:=u) (x:=x) p M.labels.prime hBin Y hy n hn
    exact ⟨h1,h2,fun q hq=>by exact_mod_cast h3 q hq⟩)
  have hFullUpper:=hUpper P rfl rfl p M.labels.prime M.labels.pattern H
  have hSum (a:I) (q:Q a):(∑ v,c a q v)≤retainedPrimeLabel P a q:=by
    change (∑ v,balancedCodeCount (retainedPrimeLabel P a q)
      (manuscriptBinDigits P D a) P.h v)≤_
    rw [balancedCodeCount_sum _ _ _ P.h_pos]
    exact Nat.sub_le _ _
  have hc (a:I) (q:Q a) (v:Fin P.h):c a q v≤p (.prime a q):=by
    change _≤M.labels.p (.prime a q)
    rw [M.labels.pattern]
    exact (Finset.single_le_sum (f:=fun v:Fin P.h=>c a q v)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ v)).trans (hSum a q)
  have hCap:=hCapacity I Q b P.h large p l c hb M.rootLower M.labels.rootBounds.2
    (fun a v=>(M.labels.codeBounds a v).2) (fun i=>(M.labels.switchBounds i).2) hPrimeUpper hc
  simp only [Nat.floor_natCast] at hCap
  obtain ⟨hRoot,hCode,hRootSwitch,hCodePrime,hSwitchPrime,hRootProd,hCodeProd,hRootSwitchProd,hCodePrimeProd,hSwitchPrimeProd⟩:=hCap
  have hBounds:=actual_bin_endpoint_bounds (x:ℝ) K.eta x P hxR K.eta_pos rfl (by simp)
  obtain ⟨hEndpoint,_hPair,_hSingle⟩:=hBounds
  have hFull:=hRoom P b x Y H hn rfl rfl le_rfl le_rfl large
  have hTuple:=hStep P rfl rfl x b le_rfl large
  have hI (w:ConstructionType large u x→ℕ)
      (hw:∀ A,0<w A ∧ actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A) :
      RowIrreducible p constructionRowSupport
        (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))) := by
    have hControl' (n:ℕ) (hn:n=⌊(x:ℝ)⌋₊) : ∀ (w':ConstructionType large u n→ℕ),
        (∀ A,0<w' A ∧ w' A≤actualFullCount Y H A) →
        RowIrreducible p constructionRowSupport
          (Finset.univ:Finset (ConstructionRow w' root s t l D c (constructionWstar w'))) := by
      subst n
      exact hControl P L M rfl rfl rfl rfl rfl hbPos
    exact hControl' x (Nat.floor_natCast x).symm w (fun A=>⟨(hw A).1,(hw A).2.2⟩)
  obtain ⟨hFullCount,_hFullMass,hMandCount,hMass⟩:=
    hSupply P rfl rfl rfl rfl rfl rfl rfl p M.labels.injective M.labels.prime M.labels.pattern
  simp only [Nat.floor_natCast] at hOptional
  obtain ⟨hY,hReserved,hBound,hSq,hRequired,hPower,hAdjust⟩:=hOptional
  have hH:1≤H:=Nat.le_floor (by simpa using Real.one_le_rpow hxR.le K.lam_pos.le)
  have hHX:=hPower K.lam (by linarith [K.lam_gap,K.mu_gap,K.alpha_gap,K.eta_small])
  have hVX:=hPower (2*K.mu) (by linarith [K.mu_gap,K.alpha_gap,K.eta_small])
  have hOver:=hOverhead P b rfl hn large root s t l c
    (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))
    M.labels.rootBounds.2 (fun a v=>(M.labels.codeBounds a v).2) (fun i=>(M.labels.switchBounds i).2) hSum rfl
  have hSmall:((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)+
      (Fintype.card (ConstructionControl large root s t l D c
        (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ)+
      primePowerCost (basePeriod Y)<ε*(x:ℝ):=by
    have hp:0<ε*(x:ℝ):=by positivity
    linarith only [hOver,hMandCount,hp]
  exact ⟨P,M,⟨⟨hY,hBound,hSq,hH,hHX,hVX,hReserved,hRequired,hAdjust,
    hRoot,hCode,hRootSwitch,hCodePrime,hSwitchPrime,hBin,hEndpoint,hRootProd,hCodeProd,
    hRootSwitchProd,hCodePrimeProd,hSwitchPrimeProd,hFull,hTuple,hSmall,hFullCount,hTuples,hFullUpper,hMass,hI⟩⟩⟩

end Erdos1189
