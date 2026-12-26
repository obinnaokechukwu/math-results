module
public import SharpSparseBases.AlgorithmMachineCopyCoordinate
public import SharpSparseBases.AlgorithmMachineWeightedMonoEmit
public import SharpSparseBases.AlgorithmTwoLocalPlan
public import SharpSparseBases.AlgorithmMachineCompactEntry

/-! Physical finite h2 monomial descriptor emitter. Actual index word,
zero/one coordinate templates, and three coefficient power words are retained;
the selected actual degree and coefficient are copied and serialized. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoMonomial
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | index | zero | one | weight (p : Fin 3) | copyWork | word | coordWork | degree | coeff | monoWork | out
deriving DecidableEq, Repr, Fintype
inductive Stage | second | first | index deriving DecidableEq, Repr, Fintype
inductive Phase | start (p : TwoPlan) | coord (p : TwoPlan) (s : Stage) (q : CopyCoordinate.Phase)
  | copyWeight (p : TwoPlan) (q : CompactCopy.Phase) | mono (q : WeightedMonoEmit.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def bitBank (x : Bool) : Bank := if x then .one else .zero
def coordSource (p : TwoPlan) : Stage→Bank
  | .second=>bitBank (p.second.getD false)
  | .first=>bitBank p.first
  | .index=>.index
def coordSlot (p : TwoPlan) (s : Stage) : CopyCoordinate.Bank→Bank
  | .source=>coordSource p s | .copyWork=>.copyWork | .word=>.word | .coordWork=>.coordWork | .degree=>.degree
def coordLayout (p : TwoPlan) (s : Stage) : Layout CopyCoordinate.Alphabet Alphabet :=
  ⟨⟨coordSlot p s,by
    intro a b h;cases s <;> cases a <;> cases b <;> simp_all [coordSlot,coordSource,bitBank] <;> split at h <;> contradiction⟩,fun _=>Equiv.refl Bool⟩
def weightSlot (p : TwoPlan) : CompactCopy.Bank→Bank
  | .source=>.weight p.power | .work=>.copyWork | .out=>.coeff
def weightLayout (p : TwoPlan) : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨weightSlot p,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def monoSlot : WeightedMonoEmit.Bank→Bank
  | .degree=>.degree | .coeff=>.coeff | .work=>.monoWork | .out=>.out
def monoLayout : Layout WeightedMonoEmit.Alphabet Alphabet :=
  ⟨⟨monoSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coordFinish (p : TwoPlan) : Stage→Phase
  | .second=>.coord p .first (.copy .take)
  | .first=>.coord p .index (.copy .take)
  | .index=>.copyWeight p .take
def firstStage (p : TwoPlan) : Stage := if p.second.isSome then .second else .first
def machine : Phase→Stmt
  | .start p=>.push .degree (fun _=>false) (.goto fun _=>.coord p (firstStage p) (.copy .take))
  | .coord p s q=>relocate (coordLayout p s) (Phase.coord p s) (fun _=>coordFinish p s) (CopyCoordinate.machine q)
  | .copyWeight p q=>relocate (weightLayout p) (Phase.copyWeight p) (fun _=>.mono .reverse) (CompactCopy.machine q)
  | .mono q=>relocate monoLayout Phase.mono (fun _=>.done) (WeightedMonoEmit.machine q)
  | .done=>.halt

def owners (idx z o : List Bool) (weights : Fin 3→List Bool) (degree coeff out : List Bool) : Bank→List Bool
  | .index=>idx | .zero=>z | .one=>o | .weight p=>weights p | .degree=>degree | .coeff=>coeff | .out=>out | _=>[]
def cfg (p : Phase) (r : Reg) (idx z o : List Bool) (weights : Fin 3→List Bool) (degree coeff out : List Bool) : Cfg :=
  ⟨some p,r,owners idx z o weights degree coeff out⟩
def coordWord (idx z o : List Bool) (p : TwoPlan) : Stage→List Bool
  | .second=>if p.second.getD false then o else z
  | .first=>if p.first then o else z
  | .index=>idx

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | start p=>simp [machine,stackCalls]
  | coord p s q=>rw [machine,relocate_calls];exact CopyCoordinate.stack_calls q
  | copyWeight p q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | mono q=>rw [machine,relocate_calls];exact WeightedMonoEmit.stack_calls q
  | done=>decide

private theorem coordGet {p s} {u : Bank→List Bool} {t : CopyCoordinate.Bank→List Bool}
    (h : project (coordLayout p s) u=t) (k : CopyCoordinate.Bank) : u (coordSlot p s k)=t k := by
  have hh:=congrFun h k;change (u (coordSlot p s k)).map id=t k at hh;simpa using hh
private theorem weightGet {p} {u : Bank→List Bool} {t : CompactCopy.Bank→List Bool}
    (h : project (weightLayout p) u=t) (k : CompactCopy.Bank) : u (weightSlot p k)=t k := by
  have hh:=congrFun h k;change (u (weightSlot p k)).map id=t k at hh;simpa using hh
private theorem monoGet {u : Bank→List Bool} {t : WeightedMonoEmit.Bank→List Bool}
    (h : project monoLayout u=t) (k : WeightedMonoEmit.Bank) : u (monoSlot k)=t k := by
  have hh:=congrFun h k;change (u (monoSlot k)).map id=t k at hh;simpa using hh

private theorem coordWord_owner (idx z o : List Bool) (weights : Fin 3→List Bool)
    (degree coeff out : List Bool) (p : TwoPlan) (s : Stage) :
    owners idx z o weights degree coeff out (coordSource p s)=coordWord idx z o p s := by
  cases s with
  | index=>rfl
  | first=>cases hp:p.first <;> simp [coordSource,coordWord,bitBank,owners,hp]
  | second=>cases hp:p.second.getD false <;> simp [coordSource,coordWord,bitBank,owners,hp]

theorem coordinate_step (p : TwoPlan) (s : Stage) (idx z o : List Bool) (weights : Fin 3→List Bool)
    (degree out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (5*(coordWord idx z o p s).length+10)
      (cfg (.coord p s (.copy .take)) r idx z o weights degree [] out)
      (cfg (coordFinish p s) none idx z o weights (true::CoeffLoad.bitField (coordWord idx z o p s)++degree) [] out) := by
  let src:=coordWord idx z o p s
  let start:=cfg (.coord p s (.copy .take)) r idx z o weights degree [] out
  have h:=CopyCoordinate.encoded_coordinate src degree r
  have hr : Related (coordLayout p s) (Phase.coord p s) (fun _=>coordFinish p s)
      (CopyCoordinate.input src degree r) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start.stk (coordSlot p s k)).map id=_
    rw [List.map_id]
    cases k
    · exact coordWord_owner idx z o weights degree [] out p s
    all_goals rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (coordLayout p s) (Phase.coord p s) (fun _=>coordFinish p s)
    CopyCoordinate.machine machine (fun _=>rfl) h hr
  have hsrc := coordGet huv .source
  have hd := coordGet huv .degree
  have hfr (j : Bank) (hj : j≠coordSource p s) (h1 : j≠.copyWork) (h2 : j≠.word) (h3 : j≠.coordWork) (h4 : j≠.degree) :
      u j=start.stk j := by apply huf; intro k;cases k <;> assumption
  have heq : u=owners idx z o weights (true::CoeffLoad.bitField src++degree) [] out := by
    funext j
    by_cases hj:j=coordSource p s
    · subst j
      change u (coordSource p s)=src at hsrc
      rw [hsrc]
      exact (coordWord_owner idx z o weights _ [] out p s).symm
    · cases j with
      | copyWork=>exact coordGet huv .copyWork
      | word=>exact coordGet huv .word
      | coordWork=>exact coordGet huv .coordWork
      | degree=>exact hd
      | index | zero | one | coeff | monoWork | out | weight _=>apply hfr _ hj <;> intro hh <;> cases hh
  subst u
  exact hu

theorem weight_step (p : TwoPlan) (idx z o : List Bool) (weights : Fin 3→List Bool)
    (degree out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*(weights p.power).length+3)
      (cfg (.copyWeight p .take) r idx z o weights degree [] out)
      (cfg (.mono .reverse) none idx z o weights degree (weights p.power) out) := by
  have hc:=CompactCopy.encoded_copy (weights p.power) [] r
  have hr : Related (weightLayout p) (Phase.copyWeight p) (fun _=>.mono .reverse)
      (CompactCopy.cfg .take r (weights p.power) [] [])
      (cfg (.copyWeight p .take) r idx z o weights degree [] out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners idx z o weights degree [] out) (weightSlot p k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (weightLayout p) (Phase.copyWeight p) (fun _=>.mono .reverse)
    CompactCopy.machine machine (fun _=>rfl) hc hr
  have heq : u=owners idx z o weights degree (weights p.power) out := by
    funext j
    cases j with
    | weight k=>
      by_cases hk:k=p.power
      · subst k;exact weightGet huv .source
      · apply huf;intro t;cases t
        · change Bank.weight k ≠ Bank.weight p.power; simpa using hk
        · intro hh; cases hh
        · intro hh; cases hh
    | copyWork=>exact weightGet huv .work
    | coeff=>simpa [owners,CompactCopy.owners,weightSlot] using weightGet huv .out
    | index | zero | one | word | coordWork | degree | monoWork | out=>apply huf;intro k;cases k <;> intro hh <;> cases hh
  subst u
  exact hu

theorem mono_step (idx z o : List Bool) (weights : Fin 3→List Bool)
    (degree coeff out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*degree.length+coeff.length+6)
      (cfg (.mono .reverse) r idx z o weights degree coeff out)
      ⟨none,none,owners idx z o weights [] [] ((CompactRecord.record degree coeff.reverse).reverse++out)⟩ := by
  have hm:=WeightedMonoEmit.encoded_monomial degree coeff out r
  have hr : Related monoLayout Phase.mono (fun _=>.done)
      (WeightedMonoEmit.cfg .reverse r degree coeff [] out)
      (cfg (.mono .reverse) r idx z o weights degree coeff out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners idx z o weights degree coeff out) (monoSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next monoLayout Phase.mono (fun _=>.done)
    WeightedMonoEmit.machine machine (fun _=>rfl) hm hr
  have heq : u=owners idx z o weights [] [] ((CompactRecord.record degree coeff.reverse).reverse++out) := by
    funext j
    cases j with
    | degree=>exact monoGet huv .degree
    | coeff=>exact monoGet huv .coeff
    | monoWork=>exact monoGet huv .work
    | out=>exact monoGet huv .out
    | index | zero | one | weight _ | copyWork | word | coordWork=>apply huf;intro k;cases k <;> intro hh <;> cases hh
  subst u
  have hh : TM2.step machine ⟨some .done,none,owners idx z o weights [] [] ((CompactRecord.record degree coeff.reverse).reverse++out)⟩=
    some ⟨none,none,owners idx z o weights [] [] ((CompactRecord.record degree coeff.reverse).reverse++out)⟩:=rfl
  have hfull:=ticks_join hu (ticks_one hh)
  convert hfull using 1


def price (b w : ℕ) (p : TwoPlan) : ℕ :=
  1+(if p.second.isSome then 3 else 2)*(5*b+10)+(2*w+3)+
    (2*((2*b+2)*(2+p.second.toList.length)+1)+w+6)

set_option linter.unusedSimpArgs false in
theorem encoded_plan (b w i n W : ℕ) (p : TwoPlan) (out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (price b w p)
      (cfg (.start p) r (bits b i) (bits b 0) (bits b 1)
        (fun a=>bits w (W*n^a.val)) [] [] out)
      ⟨none,none,owners (bits b i) (bits b 0) (bits b 1)
        (fun a=>bits w (W*n^a.val)) [] []
        ((CompactEntry.monomialWire b w (TwoPlan.eval i n W p)).reverse++out)⟩ := by
  let idx:=bits b i
  let z:=bits b 0
  let o:=bits b 1
  let weights : Fin 3→List Bool := fun a=>bits w (W*n^a.val)
  have hstart : TM2.step machine (cfg (.start p) r idx z o weights [] [] out)=
      some (cfg (.coord p (firstStage p) (.copy .take)) r idx z o weights [false] [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
    funext j;cases j <;> rfl
  have hc (s : Stage) (d : List Bool) (r' : Reg) :=
    coordinate_step p s idx z o weights d out r'
  have hlen (s : Stage) : (coordWord idx z o p s).length=b := by
    cases s <;> simp [coordWord,idx,z,o,bits_length] <;> split <;> simp [bits_length]
  have hfirst : coordWord idx z o p .first=bits b p.first.toNat := by
    cases hh:p.first <;> simp [coordWord,hh,z,o]
  have hidx : coordWord idx z o p .index=bits b i := rfl
  have hweight (d : List Bool) : Ticks (TM2.step machine) (2*w+3)
      (cfg (.copyWeight p .take) none idx z o weights d [] out)
      (cfg (.mono .reverse) none idx z o weights d (weights p.power) out) := by
    simpa [weights,bits_length] using weight_step p idx z o weights d out none
  let d:=AddressPair.degreeSingle b (TwoPlan.eval i n W p).1
  have hdlen : d.length=(2*b+2)*(2+p.second.toList.length)+1 := by
    rw [AddressPair.degreeSingle_length]; simp [TwoPlan.eval]; omega
  have hm:=mono_step idx z o weights d (weights p.power) out none
  have hm' : Ticks (TM2.step machine) (2*((2*b+2)*(2+p.second.toList.length)+1)+w+6)
      (cfg (.mono .reverse) none idx z o weights d (weights p.power) out)
      ⟨none,none,owners idx z o weights [] [] ((CompactEntry.monomialWire b w (TwoPlan.eval i n W p)).reverse++out)⟩ := by
    rw [hdlen] at hm
    simpa [weights,bits_length,CompactEntry.monomialWire,TwoPlan.eval,d] using hm
  cases hh:p.second with
  | none=>
    rw [firstStage,hh] at hstart
    have h1:=hc .first [false] r
    rw [hlen] at h1
    rw [hfirst] at h1
    have h2:=hc .index (true::CoeffLoad.bitField (bits b p.first.toNat)++[false]) none
    rw [hlen,hidx] at h2
    have hd : d=true::CoeffLoad.bitField (bits b i)++(true::CoeffLoad.bitField (bits b p.first.toNat)++[false]) := by
      simp [d,AddressPair.degreeSingle,TwoPlan.eval,hh,List.append_assoc]
    rw [←hd] at h2
    have h:=ticks_join (ticks_one hstart) (ticks_join h1 (ticks_join h2 (ticks_join (hweight d) hm')))
    convert h using 1; simp [price,hh]; ring
  | some y=>
    rw [firstStage,hh] at hstart
    have hs : coordWord idx z o p .second=bits b y.toNat := by
      cases y <;> simp [coordWord,hh,z,o]
    have h0:=hc .second [false] r
    rw [hlen,hs] at h0
    have h1:=hc .first (true::CoeffLoad.bitField (bits b y.toNat)++[false]) none
    rw [hlen,hfirst] at h1
    have h2:=hc .index (true::CoeffLoad.bitField (bits b p.first.toNat)++
      (true::CoeffLoad.bitField (bits b y.toNat)++[false])) none
    rw [hlen,hidx] at h2
    have hd : d=true::CoeffLoad.bitField (bits b i)++(true::CoeffLoad.bitField (bits b p.first.toNat)++
        (true::CoeffLoad.bitField (bits b y.toNat)++[false])) := by
      simp [d,AddressPair.degreeSingle,TwoPlan.eval,hh,List.append_assoc]
    rw [←hd] at h2
    have h:=ticks_join (ticks_one hstart) (ticks_join h0 (ticks_join h1 (ticks_join h2 (ticks_join (hweight d) hm'))))
    convert h using 1; simp [price,hh]; ring

end SharpSparseBases.Algorithm.Binary.TwoMonomial
