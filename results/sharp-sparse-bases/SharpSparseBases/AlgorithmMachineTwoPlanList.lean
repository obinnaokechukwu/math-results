module
public import SharpSparseBases.AlgorithmMachineTwoMonomial

/-! Actual finite h2 local kind controller. Only the kind pair and a
bounded program counter occur in finite control; every numeric word is
stored on physical banks. The raw kinds are parsed from their bits. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPlanList
open Turing StackLinker
open CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Kind | first (c : ColumnKind) | pair (c d : ColumnKind)
deriving DecidableEq, Repr
def Kind.plan : Kind→List TwoPlan | .first c=>firstPlan c | .pair c d=>pairPlan c d
theorem plan_length (k : Kind) : k.plan.length≤4 := by
  cases k with
  | first c=>cases c <;> decide
  | pair c d=>cases c <;> cases d <;> decide
def Kind.wire : Kind→List Bool
  | .first c=>[false,(kindCode c).1,(kindCode c).2]
  | .pair c d=>[true,(kindCode c).1,(kindCode c).2,(kindCode d).1,(kindCode d).2]
abbrev Bank := TwoMonomial.Bank ⊕ Unit
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase
  | mode | firstA (pair : Bool) | firstB (pair a : Bool) | secondA (c : ColumnKind)
  | secondB (c : ColumnKind) (a : Bool)
  | next (k : Kind) (j : Fin 5)
  | emit (k : Kind) (j : Fin 5) (p : TwoMonomial.Phase)
  | done | error
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def layout : Layout TwoMonomial.Alphabet Alphabet := ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def nextIndex (j : Fin 5) : Fin 5 := ⟨min 4 (j.val+1),by omega⟩
def machine : Phase→Stmt
  | .mode=>.pop (.inr ()) (fun _ x=>x) (.goto fun | some a=>.firstA a | none=>.error)
  | .firstA pair=>.pop (.inr ()) (fun _ x=>x) (.goto fun | some a=>.firstB pair a | none=>.error)
  | .firstB pair a=>.pop (.inr ()) (fun _ x=>x) (.goto fun
      | some b=>if pair then .secondA (decodeKind a b) else .next (.first (decodeKind a b)) 0
      | none=>.error)
  | .secondA c=>.pop (.inr ()) (fun _ x=>x) (.goto fun | some a=>.secondB c a | none=>.error)
  | .secondB c a=>.pop (.inr ()) (fun _ x=>x) (.goto fun
      | some b=>.next (.pair c (decodeKind a b)) 0 | none=>.error)
  | .next k j=>match k.plan[j.val]? with
    | none=>.load (fun _=>none) (.goto fun _=>.done)
    | some p=>.goto fun _=>.emit k j (.start p)
  | .emit k j p=>relocate layout (Phase.emit k j) (fun _=>.next k (nextIndex j)) (TwoMonomial.machine p)
  | .done | .error=>.halt
def owners (m : TwoMonomial.Bank→List Bool) (raw : List Bool) : Bank→List Bool
  | .inl b=>m b | .inr _=>raw
def state (b w i n W : ℕ) (out : List Bool) : TwoMonomial.Bank→List Bool :=
  TwoMonomial.owners (bits b i) (bits b 0) (bits b 1) (fun a=>bits w (W*n^a.val)) [] [] out
def cfg (p : Phase) (r : Reg) (b w i n W : ℕ) (out raw : List Bool) : Cfg :=
  ⟨some p,r,owners (state b w i n W out) raw⟩
def emitWire (b w i n W : ℕ) (p : TwoPlan) : List Bool :=
  CompactEntry.monomialWire b w (TwoPlan.eval i n W p)
def wires (b w i n W : ℕ) (ps : List TwoPlan) : List Bool :=
  ps.flatMap (emitWire b w i n W)
def prices (b w : ℕ) (ps : List TwoPlan) : ℕ :=
  (ps.map fun p=>TwoMonomial.price b w p+1).sum+2
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | next k j=>simp [machine];split <;> simp [stackCalls]
  | emit k j p=>rw [machine,relocate_calls];exact TwoMonomial.stack_calls p
  | _=>simp [machine,stackCalls]

theorem one_plan (b w i n W : ℕ) (k : Kind) (j : Fin 5) (p : TwoPlan)
    (hj : k.plan[j.val]?=some p) (out raw : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (1+TwoMonomial.price b w p)
      (cfg (.next k j) r b w i n W out raw)
      (cfg (.next k (nextIndex j)) none b w i n W ((emitWire b w i n W p).reverse++out) raw) := by
  have hstep : TM2.step machine (cfg (.next k j) r b w i n W out raw)=
      some (cfg (.emit k j (.start p)) r b w i n W out raw) := by
    simp [TM2.step,TM2.stepAux,machine,hj,cfg]
  have h:=TwoMonomial.encoded_plan b w i n W p out r
  have hr : Related layout (Phase.emit k j) (fun _=>.next k (nextIndex j))
      (TwoMonomial.cfg (.start p) r (bits b i) (bits b 0) (bits b 1)
        (fun a=>bits w (W*n^a.val)) [] [] out)
      (cfg (.emit k j (.start p)) r b w i n W out raw) := by
    refine ⟨rfl,rfl,?_⟩
    funext q;change ((state b w i n W out q)).map id=_;simp [state,TwoMonomial.cfg]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout (Phase.emit k j) (fun _=>.next k (nextIndex j))
    TwoMonomial.machine machine (fun _=>rfl) h hr
  have he : u=owners (state b w i n W ((emitWire b w i n W p).reverse++out)) raw := by
    funext q
    cases q with
    | inl q=>have h:=congrFun huv q;change (u (.inl q)).map id=_ at h
             simpa [state,emitWire,owners] using h
    | inr q=>exact huf _ (by intro t e;cases e)
  subst u
  exact ticks_join (ticks_one hstep) hu

theorem rest_plans (b w i n W : ℕ) (k : Kind) (j : Fin 5) (out raw : List Bool) (r : Reg)
    (hj : j.val≤k.plan.length) :
    Ticks (TM2.step machine) (prices b w (k.plan.drop j.val))
      (cfg (.next k j) r b w i n W out raw)
      ⟨none,none,owners (state b w i n W ((wires b w i n W (k.plan.drop j.val)).reverse++out)) raw⟩ := by
  by_cases he : j.val=k.plan.length
  · have hh : k.plan[j.val]?=none:=List.getElem?_eq_none (by omega)
    have hstep : TM2.step machine (cfg (.next k j) r b w i n W out raw)=
        some (cfg .done none b w i n W out raw) := by simp [TM2.step,TM2.stepAux,machine,hh,cfg]
    have hlast : TM2.step machine (cfg .done none b w i n W out raw)=
        some ⟨none,none,owners (state b w i n W out) raw⟩:=rfl
    have ht:=ticks_join (ticks_one hstep) (ticks_one hlast)
    simpa [he,prices,wires] using ht
  · have hl : j.val<k.plan.length:=by omega
    let p:=k.plan[j.val]'hl
    have hp : k.plan[j.val]?=some p:=List.getElem?_eq_getElem hl
    have hnext : (nextIndex j).val=j.val+1:=by have hh:=plan_length k; simp [nextIndex];omega
    have hdrop : k.plan.drop j.val=p::k.plan.drop (nextIndex j).val := by
      rw [hnext]; exact (List.drop_eq_getElem_cons hl)
    have ht:=one_plan b w i n W k j p hp out raw r
    have ht' := rest_plans b w i n W k (nextIndex j) ((emitWire b w i n W p).reverse++out) raw none (by omega)
    have hfull:=ticks_join ht ht'
    rw [hdrop]
    simp only [prices,List.map_cons,List.sum_cons,wires,List.flatMap_cons,List.reverse_append,List.append_assoc]
    convert hfull using 1 <;> simp [prices,wires,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
termination_by k.plan.length-j.val
decreasing_by omega

set_option linter.unusedSimpArgs false in
theorem parse_kind (b w i n W : ℕ) (k : Kind) (out raw : List Bool) (r : Reg) :
    ∃ r',Ticks (TM2.step machine) k.wire.length
      (cfg .mode r b w i n W out (k.wire++raw))
      (cfg (.next k 0) r' b w i n W out raw) := by
  cases k with
  | first c=>
    let a:=(kindCode c).1
    let z:=(kindCode c).2
    have h1 : TM2.step machine (cfg .mode r b w i n W out (false::a::z::raw))=
        some (cfg (.firstA false) (some false) b w i n W out (a::z::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h2 : TM2.step machine (cfg (.firstA false) (some false) b w i n W out (a::z::raw))=
        some (cfg (.firstB false a) (some a) b w i n W out (z::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h3 : TM2.step machine (cfg (.firstB false a) (some a) b w i n W out (z::raw))=
        some (cfg (.next (.first c) 0) (some z) b w i n W out raw) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,a,z,decodeKind_exact];funext q;cases q <;> rfl
    exact ⟨some z,.cons h1 (.cons h2 (.cons h3 (.nil _)))⟩
  | pair c d=>
    let a:=(kindCode c).1
    let z:=(kindCode c).2
    let u:=(kindCode d).1
    let v:=(kindCode d).2
    have h1 : TM2.step machine (cfg .mode r b w i n W out (true::a::z::u::v::raw))=
        some (cfg (.firstA true) (some true) b w i n W out (a::z::u::v::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h2 : TM2.step machine (cfg (.firstA true) (some true) b w i n W out (a::z::u::v::raw))=
        some (cfg (.firstB true a) (some a) b w i n W out (z::u::v::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h3 : TM2.step machine (cfg (.firstB true a) (some a) b w i n W out (z::u::v::raw))=
        some (cfg (.secondA c) (some z) b w i n W out (u::v::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,a,z,decodeKind_exact];funext q;cases q <;> rfl
    have h4 : TM2.step machine (cfg (.secondA c) (some z) b w i n W out (u::v::raw))=
        some (cfg (.secondB c u) (some u) b w i n W out (v::raw)) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext q;cases q <;> rfl
    have h5 : TM2.step machine (cfg (.secondB c u) (some u) b w i n W out (v::raw))=
        some (cfg (.next (.pair c d) 0) (some v) b w i n W out raw) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,u,v,decodeKind_exact];funext q;cases q <;> rfl
    exact ⟨some v,.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.nil _)))))⟩

theorem encoded_kind (b w i n W : ℕ) (k : Kind) (out raw : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (k.wire.length+prices b w k.plan)
      (cfg .mode r b w i n W out (k.wire++raw))
      ⟨none,none,owners (state b w i n W ((wires b w i n W k.plan).reverse++out)) raw⟩ := by
  obtain ⟨r',h⟩:=parse_kind b w i n W k out raw r
  have h':=rest_plans b w i n W k 0 out raw r' (Nat.zero_le _)
  exact ticks_join h h'

end SharpSparseBases.Algorithm.Binary.TwoPlanList
