module
public import SharpSparseBases.AlgorithmMachineCountCoefficient
public import SharpSparseBases.AlgorithmMachinePadWord
public import SharpSparseBases.AlgorithmMachineMulAddFrame

/-! # Actual physical source coefficient times score multiplier.
The coefficient reader's real output owner becomes the zero-extension
input. Its output is the actual multiplication factor owner. The
already-encoded multiplier and running accumulator are preserved
during DP and padding. Physical schoolbook multiplication and
addition then produce the exact next nonnegative accumulator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreTerm
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := CountCoefficient.Bank ⊕ (MulAdd.Bank ⊕ Bool)
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | coeff (p : CountCoefficient.Phase) | pad (p : PadWord.Phase) |
  mul (p : MulAdd.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def coefficientLayout : Layout CountCoefficient.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def mulSlot (b : MulAdd.Bank) : Bank := .inr (.inl b)
def mulLayout : Layout MulAdd.Alphabet Alphabet :=
  ⟨⟨mulSlot,fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)⟩,fun _=>Equiv.refl Bool⟩
def padSlot : PadWord.Bank→Bank
  | .word=>.inl (.inr .out)
  | .count=>.inr (.inr false)
  | .temp=>.inr (.inr true)
  | .out=>mulSlot (.mul .factor)
def padLayout : Layout PadWord.Alphabet Alphabet :=
  ⟨⟨padSlot,by intro a b h;cases a <;> cases b <;> simp_all [padSlot,mulSlot]⟩,fun _=>Equiv.refl Bool⟩

def mulStart : MulAdd.Phase := .mul (.initRead,.done)
def machine : Phase→Stmt
  | .coeff p=>relocate coefficientLayout Phase.coeff (fun _=>.pad .take) (CountCoefficient.machine p)
  | .pad p=>relocate padLayout Phase.pad (fun _=>.mul mulStart) (PadWord.machine p)
  | .mul p=>relocate mulLayout Phase.mul (fun _=>.done) (MulAdd.machine p)
  | .done=>.halt

def owners (s : ∀ b,List (CountCoefficient.Alphabet b)) (m : ∀ b,List (MulAdd.Alphabet b))
    (count temp : List Bool) : ∀ b,List (Alphabet b)
  | .inl b=>s b
  | .inr (.inl b)=>m b
  | .inr (.inr false)=>count
  | .inr (.inr true)=>temp

def input (D w off p c a : ℕ) (wire : List Bool) : Cfg :=
  ⟨some (.coeff (.dp (.base .next))),none,
    owners (CountCoefficient.input D w off wire).stk
      (MulAdd.owners (MultiplicationTM2.bank (MultiplicationMachine.start (bits (w+p) c).reverse []))
        (bits (w+p) a) [] [] [] [])
      (List.replicate p false) []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | coeff p=>rw [machine,relocate_calls];exact CountCoefficient.stack_calls p
  | pad p=>rw [machine,relocate_calls];exact (PadWord.stack_calls p).trans (by decide)
  | mul p=>rw [machine,relocate_calls];exact (MulAdd.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded (caps : Degree) (fs : List Factor) (T W M : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M)
    (q : Degree) (s : CoeffLoop.Split) (hq : CoeffLoop.splitTable q (coefficientDP caps fs)=some s)
    (p c a : ℕ) :
    let w:=FactorLoop.commonWidth fs T W
    let v:=w+p
    let D:=(degrees caps).length
    let off:=s.pre.length*w
    let x:=lookup (coefficientDP caps fs) q
    c<2^v→c*x+a<2^v→
    ∃ n≤D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
          (2*w+p+4)+(20*v^2+26*v+11)+1,
      ∃ r,Ticks (TM2.step machine) n (input D w off p c a (FactorLoop.rawDPWire w caps fs))
        ⟨none,r,owners (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
          (MulAdd.afterAdd v c x a) [] []⟩ := by
  intro w v D off x hc hfit
  let wire:=FactorLoop.rawDPWire w caps fs
  let row:=encodeRow w (coefficientDP caps fs)
  obtain ⟨hs,hx⟩:=CoeffLoop.splitTable_some q _ s hq
  have hex : (q,s.value)∈coefficientDP caps fs := by rw [hs];simp
  have hval : x<2^w := by
    change lookup (coefficientDP caps fs) q<2^w
    rw [hx]
    exact FactorLoop.coefficientDP_all_fits caps fs T W hT hW _ hex
  have hv : x<2^v:=hval.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨n,hn,ht⟩:=CountCoefficient.encoded caps fs T W M hT hW hM q s hq
  have hrel : Related coefficientLayout Phase.coeff (fun _=>.pad .take)
      (CountCoefficient.input D w off wire) (input D w off p c a wire) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    change ((CountCoefficient.input D w off wire).stk b).map id=_
    simp
  obtain ⟨u,hu,huView,huFrame⟩:=halt_to_next coefficientLayout Phase.coeff (fun _=>.pad .take)
    CountCoefficient.machine machine (fun _=>rfl) ht hrel
  have hcheck : ∀ b, u (.inl b)=(CountCoefficient.output w row (bits w x)).stk b := by
    intro b
    have h:=congrFun huView b
    change (u (.inl b)).map id=_ at h
    rw [List.map_id_fun] at h
    exact h
  have hframe : ∀ b, u (.inr b)=(input D w off p c a wire).stk (.inr b) := by
    intro b
    exact huFrame _ (by intro k e;cases e)
  have hpad:=PadWord.encoded w p x hval none
  have hp : Related padLayout Phase.pad (fun _=>.mul mulStart)
      (PadWord.cfg (some .take) none (bits w x) (List.replicate p false) [] [])
      ⟨some (.pad .take),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b <;> simp [project,padLayout,padSlot,mulSlot,hcheck,hframe,CountCoefficient.output,
      CountCoefficient.owners,input,owners,PadWord.cfg,PadWord.owners,MulAdd.owners,
      MultiplicationTM2.bank,MultiplicationMachine.start,RowLookup.owners]
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next padLayout Phase.pad (fun _=>.mul mulStart)
    PadWord.machine machine (fun _=>rfl) hpad hp
  have hm : Related mulLayout Phase.mul (fun _=>.done) (MulAdd.input v c x a)
      ⟨some (.mul mulStart),none,z⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    change (z (mulSlot b)).map id=_
    rw [List.map_id_fun]
    by_cases hb : b=.mul .factor
    · subst b
      have h:=congrFun hzView PadWord.Bank.out
      change (z (mulSlot (.mul .factor))).map id=bits (w+p) x at h
      rw [List.map_id_fun] at h
      exact h
    · have hslot : ∀ k,mulSlot b≠padLayout.slot k := by
        intro k e
        cases k with
        | out=>exact hb (Sum.inl.inj (Sum.inr.inj e))
        | _=>cases e
      rw [hzFrame _ hslot]
      change u (.inr (.inl b))=_
      rw [hframe]
      cases b with
      | mul b=>cases b <;> first | exact False.elim (hb rfl) | rfl
      | _=>rfl
  obtain ⟨m,hmn,r,hmt⟩:=MulAdd.multiply_accumulate_all v c x a hc hv hfit
  obtain ⟨t,htr,hview,hremain⟩:=halt_to_next mulLayout Phase.mul (fun _=>.done)
    MulAdd.machine machine (fun _=>rfl) hmt hm
  have he : t=owners (CountCoefficient.output w row []).stk (MulAdd.afterAdd v c x a) [] [] := by
    funext b
    cases b with
    | inl b=>
      rw [hremain (.inl b) (by intro k e;cases e)]
      change z (.inl b)=_
      by_cases h : b=.inr .out
      · subst b
        have h₁:=congrFun hzView PadWord.Bank.word
        change (z (.inl (.inr .out))).map id=[] at h₁
        rw [List.map_id_fun] at h₁
        exact h₁
      · have hn : ∀ k,Sum.inl b≠padLayout.slot k := by
          intro k e
          cases k with
          | word=>exact h (Sum.inl.inj e)
          | _=>cases e
        rw [hzFrame _ hn]
        change u (.inl b)=_
        rw [hcheck]
        cases b with
        | inl b=>rfl
        | inr b=>cases b <;> first | rfl | exact False.elim (h rfl)
    | inr b=>
      cases b with
      | inl b=>
        have h:=congrFun hview b
        change (t (mulSlot b)).map id=MulAdd.afterAdd v c x a b at h
        rw [List.map_id_fun] at h
        exact h
      | inr b=>
        rw [hremain (.inr (.inr b)) (by intro k e;cases e)]
        cases b
        · have h:=congrFun hzView PadWord.Bank.count
          change (z (.inr (.inr false))).map id=[] at h
          rw [List.map_id_fun] at h
          exact h
        · have h:=congrFun hzView PadWord.Bank.temp
          change (z (.inr (.inr true))).map id=[] at h
          rw [List.map_id_fun] at h
          exact h
  have hhalt : TM2.step machine ⟨some .done,r,t⟩=some
      ⟨none,r,owners (CountCoefficient.output w row []).stk (MulAdd.afterAdd v c x a) [] []⟩ := by
    rw [he]
    rfl
  refine ⟨n+(2*w+p+4)+m+1,?_,r,ticks_join (ticks_join (ticks_join hu hz) htr) (ticks_one hhalt)⟩
  change n≤D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12 at hn
  omega

end SharpSparseBases.Algorithm.Binary.ScoreTerm
