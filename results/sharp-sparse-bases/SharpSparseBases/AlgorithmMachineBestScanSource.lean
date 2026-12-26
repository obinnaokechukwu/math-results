module
public import SharpSparseBases.AlgorithmMachineBestScanRun
public import SharpSparseBases.AlgorithmMachineTrialBest
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestScan
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

def value (a:Record):ℚ := (a.num:ℚ)/a.den

theorem pick_eq (a b:Record) (ha:0<a.den) (hb:0<b.den) :
    pick a b=if value a≤value b then a else b := by
  unfold pick value
  simp only [RatioCompare.ratio_le_iff _ _ _ _ ha hb]

theorem pick_assoc (a b c:Record) (ha:0<a.den) (hb:0<b.den) (hc:0<c.den) :
    pick (pick a b) c=pick a (pick b c) := by
  rw [pick_eq a b ha hb,pick_eq b c hb hc]
  by_cases h1:value a≤value b <;> by_cases h2:value b≤value c
  · simp only [ite_eq_left h1,ite_eq_left h2]
    rw [pick_eq a c ha hc,ite_eq_left (h1.trans h2),pick_eq a b ha hb,ite_eq_left h1]
  · simp only [ite_eq_left h1,ite_eq_right h2]
  · simp only [ite_eq_right h1,ite_eq_left h2]
    rw [pick_eq b c hb hc,ite_eq_left h2,pick_eq a b ha hb,ite_eq_right h1]
  · simp only [ite_eq_right h1,ite_eq_right h2]
    rw [pick_eq b c hb hc,ite_eq_right h2,pick_eq a c ha hc,ite_eq_right (not_le.mpr ((lt_of_not_ge h2).trans (lt_of_not_ge h1)))]

theorem fold_assoc (a b:Record) (bs:List Record) (ha:0<a.den) (hb:0<b.den)
    (hbs:∀c∈bs,0<c.den) :
    bs.foldl pick (pick a b)=pick a (bs.foldl pick b) := by
  induction bs generalizing b with
  | nil=>rfl
  | cons c cs ih=>
    have hc:=hbs c (by simp)
    simp only [List.foldl_cons]
    rw [pick_assoc a b c ha hb hc]
    apply ih
    unfold pick
    split <;> assumption
    intro t ht
    exact hbs t (by simp [ht])

theorem fold_positive (b:Record) (bs:List Record) (hb:0<b.den)
    (hbs:∀c∈bs,0<c.den) : 0<(bs.foldl pick b).den := by
  induction bs generalizing b with
  | nil=>exact hb
  | cons c cs ih=>
    simp only [List.foldl_cons]
    apply ih
    · unfold pick
      split
      · exact hb
      · exact hbs c (by simp)
    · intro x hx
      exact hbs x (by simp [hx])

theorem fold_argmax (a:Record) (bs:List Record) (ha:0<a.den)
    (hbs:∀c∈bs,0<c.den) :
    argmax (fun c:Record=>-value c) (a::bs)=some (bs.foldl pick a) := by
  induction bs generalizing a with
  | nil=>rfl
  | cons b bs ih=>
    have hb:=hbs b (by simp)
    have htail:∀c∈bs,0<c.den:=fun c hc=>hbs c (by simp [hc])
    rw [argmax,ih b hb htail,List.foldl_cons,fold_assoc a b bs ha hb htail]
    have hpos:=fold_positive b bs hb htail
    rw [pick_eq a _ ha hpos]
    by_cases h:value a≤value (bs.foldl pick b) <;> simp [h]


theorem argmax_map_value {A:Type} (f:A→Record) (score:A→ℚ) (xs:List A)
    (h:∀x∈xs,value (f x)=score x) :
    argmax (fun c:Record=>-value c) (xs.map f)=(argmax (fun x=>-score x) xs).map f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,argmax]
    rw [ih (fun y hy=>h y (by simp [hy]))]
    cases e:argmax (fun x=>-score x) xs with
    | none=>rfl
    | some y=>
      have hy: y∈xs:=(argmax_mem_max _ e).1
      simp only [Option.map_some,h x (by simp),h y (by simp [hy])]
      split <;> rfl

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def trialRecord (order:∀i,List (Z i)) (u:ℕ) (r:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (t:Trial (Fin C) (GridBox R N Z)):Record :=
  ⟨(fraction t).numerator.toNat,(fraction t).denominator,
    TrialBest.trialPayload order (2*u+1) (fraction t) r t⟩

theorem trialRecord_value (order:∀i,List (Z i)) (u:ℕ) (r:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (t:Trial (Fin C) (GridBox R N Z)) (h:0≤(fraction t).numerator)
    (hval:(fraction t).value=ratio r t) :
    value (trialRecord order u r fraction t)=ratio r t := by
  rw [←hval,TrialBest.fraction_value_nat _ h]
  rfl

/-- Actual raw scan of the supplied positive candidate records agrees with
the source's earliest minimum among its positive-mark trials. -/
theorem encoded_source_best_one_tape
    (order:∀i,List (Z i)) (u M:ℕ) (r:Finset (Fin C))
    (fraction:Trial (Fin C) (GridBox R N Z)→Fraction)
    (ts:List (Trial (Fin C) (GridBox R N Z)))
    (a:Trial (Fin C) (GridBox R N Z)) (bs:List (Trial (Fin C) (GridBox R N Z)))
    (hfilter:ts.filter (fun t=>decide (0<(newlyServed r t).card))=a::bs)
    (hval:∀t∈a::bs,0≤(fraction t).numerator ∧ (fraction t).value=ratio r t)
    (hgood:∀t∈a::bs,Good u M (trialRecord order u r fraction t)) :
    let f:=trialRecord order u r fraction
    ∃ best, bestTrial r ts=some best ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ n≤ordinaryClock u M bs.length,
        TrCfg (state none (some false) (clean [] (BestLoad.word (2*u+1) (f best)) (fun _=>[]))) z ∧
        Ticks (TM1.step (tr machine)) n (tapeInput (scanWire u (f a) (bs.map f))) z := by
  intro f
  have ha:=hgood a (by simp)
  have hg:∀b∈bs.map f,Good u M b:=by
    intro b hb
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    exact hgood t (by simp [ht])
  obtain ⟨best,hbest⟩:=argmax_some (fun t=>-ratio r t) (xs:=a::bs) (by simp)
  have hsource:bestTrial r ts=some best:=by rw [bestTrial,hfilter,hbest]
  have he:=argmax_map_value f (ratio r) (a::bs)
    (fun t ht=>trialRecord_value order u r fraction t (hval t ht).1 (hval t ht).2)
  rw [hbest] at he
  simp only [List.map_cons,Option.map_some] at he
  rw [fold_argmax (f a) (bs.map f) ha.2.1 (fun b hb=>(hg b hb).2.1)] at he
  have he':(bs.map f).foldl pick (f a)=f best:=Option.some.inj he
  obtain ⟨z,n,hn,hrel,hrun⟩:=encoded_scan_one_tape u M (f a) (bs.map f) ha hg
  rw [he'] at hrel
  exact ⟨best,hsource,z,n,by simpa using hn,hrel,hrun⟩

end SharpSparseBases.Algorithm.Binary.BestScan
