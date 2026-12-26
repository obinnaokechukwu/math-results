module
public import SharpSparseBases.AlgorithmMachineRawScoreFrames
public import SharpSparseBases.AlgorithmMachineRawPrepSource
public import SharpSparseBases.AlgorithmMachineSourceCoefficient

/-! # Actual raw score contribution with no prepared address or magnitude
The exact source raw caps odometer and compact factor/address/query
prep feed the same physical coefficient banks. A retained original
denominator list is physically filtered by a unary term index and
the numerator multiplied by all other denominator words. Its actual
reversed result becomes the exact score multiplier input, then the
actual coefficient value is added to the running sum. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScore
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

def RawPrice (b w p : ℕ) (caps fsQ : Degree) (fs : List Factor)
    (pre post : List ℕ) (target : ℕ) (M off : ℕ) : ℕ :=
  let v:=w+p
  let D:=(degrees caps).length
  RawCompactPrep.rawPrice b w caps fs fsQ+1+
  (3*(MultiplierProduct.wire v (pre++target::post)).length+pre.length+5+
    (pre++post).length*(20*v^2+21*v+9)+2*v+7)+
  (D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
    (2*w+p+4)+(20*v^2+26*v+11)+1)+1

theorem prep_initial (b w p a num index : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ) :
    Related prepLayout Phase.prep (fun _=>.reset)
      (RawCompactPrep.input b w caps fs q) (input b w p a num index caps q fs ds) := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  rw [prep_project]
  unfold prepSlot
  cases h:prepAlias k with
  | none=>simp only [input,owners,h,Option.isSome_none];rfl
  | some v=>
    change targetInput w p a v=_
    exact (prep_alias_input b w p a caps q fs k v h).symm

theorem multiplier_start (b w p a num index : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ)
    (u : Bank→List Bool) (hframe : ∀ k,(∀ j,k≠prepSlot j)→u k=(input b w p a num index caps q fs ds).stk k) :
    Related multiplierLayout Phase.multiplier (fun _=>.score (.coeff (.dp (.base .next))))
      (SelectedMultiplier.input (w+p) num index ds) ⟨some (.multiplier (.select (.head false))),none,u⟩ := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  rw [multiplier_project]
  by_cases hk:k=multiplierOut
  · subst k
    change u (.inl multiplierBank)=[]
    rw [hframe _ (prep_frame_score multiplierBank (by decide) (by decide) (by decide) (by decide) (by decide))]
    rfl
  · have hh:multiplierSlot k=.inr (.inr k):=by unfold multiplierSlot;rw [ite_eq_right hk]
    rw [hh]
    change u (.inr (.inr k))=_
    rw [hframe _ (prep_frame_multiplier k)]
    change (if k=multiplierOut then [] else (SelectedMultiplier.input (w+p) num index ds).stk k)=_
    rw [ite_eq_right hk]

theorem score_start (b w p a num index D off c : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ)
    (wire : List Bool) (u z : Bank→List Bool)
    (hframe : ∀ k,(∀ j,k≠prepSlot j)→u k=(input b w p a num index caps q fs ds).stk k)
    (hmframe : ∀ k,(∀ j,k≠multiplierSlot j)→z k=u k)
    (hcount : u (.inl countBank)=List.replicate D false)
    (hwire : u (.inl wireBank)=wire)
    (hzero : u (.inl zeroBank)=RowLoop.zeroWord w)
    (hoff : u (.inl offsetBank)=List.replicate off false)
    (hstride : u (.inl strideBank)=List.replicate w false)
    (hmul : z (.inl multiplierBank)=(bits (w+p) c).reverse) :
    Related scoreLayout Phase.score (fun _=>.done) (ScoreTerm.input D w off p c a wire)
      ⟨some (.score (.coeff (.dp (.base .next)))),none,z⟩ := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  rw [score_project]
  change z (.inl k)=(ScoreTerm.input D w off p c a wire).stk k
  by_cases hm:k=multiplierBank
  · subst k
    exact hmul
  rw [hmframe _ (multiplier_frame_score k hm)]
  by_cases hc:k=countBank
  · subst k;exact hcount
  by_cases hw:k=wireBank
  · subst k;exact hwire
  by_cases hz:k=zeroBank
  · subst k;exact hzero
  by_cases ho:k=offsetBank
  · subst k;exact hoff
  by_cases hs:k=strideBank
  · subst k;exact hstride
  rw [hframe _ (prep_frame_score k hc hw hz ho hs)]
  exact target_input_delta w p a D off c wire k hc hw ho hs hm

theorem encoded (b T W M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hcap : ∀ x∈caps,x<2^b)
    (hmon : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : BoundedDegree caps q)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) (hM : ∀ f∈fs,f.length≤M)
    (p a num : ℕ) (pre post : List ℕ) (target : ℕ) :
    let w:=FactorLoop.commonWidth fs T W
    let v:=w+p
    let c:=num*(pre++post).prod
    let x:=lookup (coefficientDP caps fs) q
    num<2^v→(∀ y∈pre++post,0<y ∧ y<2^v)→c<2^v→c*x+a<2^v→
    ∃ i, CoeffLoop.degreeOffset q (degrees caps)=some i ∧
      ∃ n≤RawPrice b w p caps q fs pre post target M (i*w),∃ r,
        Ticks (TM2.step machine) n
          (input b w p a num pre.length caps q fs (pre++target::post))
          ⟨none,r,owners (ScoreTerm.owners
            (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
            (MulAdd.afterAdd v c x a) [] [])
            (RawCompactPrep.output b w caps fs q).stk
            (SelectedMultiplier.output v c (pre++target::post)).stk⟩ := by
  intro w v c x hnum hden hc hfit
  let ds:=pre++target::post
  let wire:=FactorLoop.rawDPWire w caps fs
  let D:=(degrees caps).length
  obtain ⟨s₀,hs₀,_,_,n,hn,ht⟩:=RawCompactPrep.encoded_source_prep b w caps fs q hcap hmon hq
  have hi : CoeffLoop.degreeOffset q (degrees caps)=some s₀.pre.length := by
    have h:=CoeffLoop.splitTable_degreeOffset q (baseTable caps)
    rw [hs₀,AddressAction.base_keys] at h
    exact h.symm
  obtain ⟨s,hs,hsLen⟩:=CountCoefficient.source_split caps fs q s₀.pre.length hi
  let off:=s₀.pre.length*w
  have hfields:=RawCompactPrep.prep_output_fields b w caps fs q s₀ hs₀
  have hh:=prep_initial b w p a num pre.length caps q fs ds
  obtain ⟨u,hu,hv₁,hframe₁⟩:=halt_to_next prepLayout Phase.prep (fun _=>.reset)
    RawCompactPrep.machine machine (fun _=>rfl) ht hh
  change Ticks (TM2.step machine) n _ ⟨some .reset,(RawCompactPrep.output b w caps fs q).var,u⟩ at hu
  rw [hfields.1] at hu
  have hp : ∀ k,u (prepSlot k)=(RawCompactPrep.output b w caps fs q).stk k := by
    intro k
    have h:=congrFun hv₁ k
    rw [prep_project] at h
    exact h
  have hframe : ∀ k,(∀ j,k≠prepSlot j)→u k=(input b w p a num pre.length caps q fs ds).stk k := hframe₁
  have hreset : TM2.step machine ⟨some .reset,some true,u⟩=
    some ⟨some (.multiplier (.select (.head false))),none,u⟩ := rfl
  have hmult:=multiplier_start b w p a num pre.length caps q fs ds u hframe
  obtain ⟨m,hm,hmt⟩:=SelectedMultiplier.encoded v num pre post target hnum hden hc
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next multiplierLayout Phase.multiplier
    (fun _=>.score (.coeff (.dp (.base .next)))) SelectedMultiplier.machine machine (fun _=>rfl) hmt hmult
  have hmprod : z (.inl multiplierBank)=(bits v c).reverse := by
    have h:=congrFun hzView multiplierOut
    rw [multiplier_project] at h
    exact h
  have hcount : u (.inl countBank)=List.replicate D false := (hp (.prep .count)).trans hfields.2.2.1
  have hzero : u (.inl zeroBank)=RowLoop.zeroWord w := (hp (.prep CompactPrep.widthBank)).trans hfields.2.2.2.1
  have hoff : u (.inl offsetBank)=List.replicate off false := (hp (.prep .offset)).trans hfields.2.2.2.2.1
  have hwire : u (.inl wireBank)=wire := (hp (.prep .dpWire)).trans hfields.2.2.2.2.2
  have hstride : u (.inl strideBank)=List.replicate w false := hp (.prep .queryWidth)
  have hscore := score_start b w p a num pre.length D off c caps q fs ds wire u z hframe
    hzFrame hcount hwire hzero hoff hstride hmprod
  obtain ⟨l,hl,r,hlt⟩:=ScoreTerm.encoded caps fs T W M hT hW hM q s hs p c a hc hfit
  rw [hsLen] at hlt hl
  obtain ⟨t,ht',htView,htFrame⟩:=halt_to_next scoreLayout Phase.score (fun _=>.done)
    ScoreTerm.machine machine (fun _=>rfl) hlt hscore
  let final:=ScoreTerm.owners (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
    (MulAdd.afterAdd v c x a) [] []
  have hmultView : ∀ k,z (multiplierSlot k)=(SelectedMultiplier.output v c ds).stk k := by
    intro k
    have h:=congrFun hzView k
    rw [multiplier_project] at h
    exact h
  have he : t=owners final (RawCompactPrep.output b w caps fs q).stk (SelectedMultiplier.output v c ds).stk := by
    funext k
    cases k with
    | inl k=>
      have h:=congrFun htView k
      rw [score_project] at h
      exact h
    | inr k=>
      rw [htFrame (.inr k) (by intro j e;cases e)]
      change z (.inr k)=_
      cases k with
      | inl k=>
        rw [hzFrame _ (multiplier_frame_prep k)]
        change u (.inr (.inl k))=_
        cases hk:prepAlias k with
        | none=>
          have h:=hp k
          unfold prepSlot at h
          rw [hk] at h
          change u (.inr (.inl k))=_ at h
          simpa [owners,hk] using h
        | some b=>
          rw [hframe _ (by
            intro j e
            unfold prepSlot at e
            cases hj:prepAlias j with
            | some a=>rw [hj] at e;cases e
            | none=>
              rw [hj] at e
              have he:=Sum.inl.inj (Sum.inr.inj e)
              rw [←he,hk] at hj
              contradiction)]
          simp only [input,owners,hk,Option.isSome_some,ite_true]
      | inr k=>
        by_cases hk:k=multiplierOut
        · subst k
          rw [hzFrame _ (by
            intro j e
            change (Sum.inr (Sum.inr multiplierOut):Bank)=multiplierSlot j at e
            unfold multiplierSlot at e
            by_cases h:j=multiplierOut
            · rw [ite_eq_left h] at e;cases e
            · rw [ite_eq_right h] at e
              exact h (Sum.inr.inj (Sum.inr.inj e)).symm)]
          change u (.inr (.inr multiplierOut))=_
          rw [hframe _ (prep_frame_multiplier multiplierOut)]
          rfl
        · have h:=hmultView k
          unfold multiplierSlot at h
          rw [ite_eq_right hk] at h
          simp only [owners,hk,ite_false]
          exact h
  have hhalt : TM2.step machine ⟨some .done,r,t⟩=some
      ⟨none,r,owners final (RawCompactPrep.output b w caps fs q).stk (SelectedMultiplier.output v c ds).stk⟩ := by
    rw [he];rfl
  refine ⟨s₀.pre.length,hi,n+1+m+l+1,?_,r,
    ticks_join (ticks_join (ticks_join (ticks_join hu (ticks_one hreset)) hz) ht') (ticks_one hhalt)⟩
  change l≤D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
    (2*w+p+4)+(20*v^2+26*v+11)+1 at hl
  change m≤3*(MultiplierProduct.wire v ds).length+pre.length+5+
    (pre++post).length*(20*v^2+21*v+9)+2*v+7 at hm
  change n+1+m+l+1≤RawCompactPrep.rawPrice b w caps fs q+1+
    (3*(MultiplierProduct.wire v ds).length+pre.length+5+
      (pre++post).length*(20*v^2+21*v+9)+2*v+7)+
    (D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
      (2*w+p+4)+(20*v^2+26*v+11)+1)+1
  omega

end SharpSparseBases.Algorithm.Binary.RawScore
