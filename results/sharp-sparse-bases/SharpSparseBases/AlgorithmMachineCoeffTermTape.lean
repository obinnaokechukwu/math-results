module
public import SharpSparseBases.AlgorithmMachineCoeffTerm

/-! # Ordinary one-tape execution of a physically addressed DP term.
The input row is exactly the coefficient-table value stream and the
output is the accumulator plus one actual recurrence summand. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffTerm
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase := ⟨.done⟩
def phaseCode : Phase→RowLookup.Phase ⊕ (MulAdd.Phase ⊕ Unit)
  | .read p=>.inl p | .compute p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase := Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputLength (w : ℕ) (pre word tail : List Bool) := pre.length+word.length+tail.length+w

theorem input_bound (w c a : ℕ) (pre word tail : List Bool) :
    Bounded (input w c a pre word tail).stk (inputLength w pre word tail) := by
  intro k
  cases k with
  | mulAdd b=>
    by_cases h : b=.mul .factor
    · subst b
      simp [input,owners,inputLength,Function.update]
    · change (Function.update (MulAdd.input w c 0 a).stk (.mul .factor) [] b).length≤_
      rw [Function.update_of_ne h]
      exact (MulAdd.input_bound w c 0 a b).trans (by unfold inputLength;omega)
  | row=>simp [input,owners,inputLength]; omega
  | skip=>simp [input,owners,inputLength,RowLookup.tokens]; omega
  | width=>simp [input,owners,inputLength,RowLookup.tokens]; omega
  | work=>simp [input,owners]
  | reversed=>simp [input,owners]

def termClock (w L : ℕ) : ℕ :=
  let t:=20*w^2+29*w+2*L+17
  t*(1+4*(2*(L+t*4)+3))

theorem coefficient_term_one_tape (w c a v : ℕ) (hc : c<2^w) (hv : v<2^w)
    (h : c*v+a<2^w) (pre tail : List Bool) :
    let L:=inputLength w pre (bits w v) tail
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤termClock w L,∃ r s,
      TrCfg (⟨none,r,s⟩ : Cfg) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w c a pre (bits w v) tail)) z ∧
      s (.mulAdd .result)=bits w (c*v+a) ∧ s .row=pre++bits w v++tail := by
  intro L
  obtain ⟨n,hn,r,s,ht,hout,hrow⟩:=coefficient_term w c a v hc hv h pre tail
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound w c a pre (bits w v) tail)) _ 4
    (input_bound w c a pre (bits w v) tail) stack_calls
  refine ⟨z,t,ht'.trans ?_,r,s,hr,hs,hout,hrow⟩
  have hn' : n≤20*w^2+29*w+2*L+17 := by
    have hpre : pre.length≤L := by unfold L inputLength;omega
    omega
  unfold termClock
  exact Nat.mul_le_mul hn' (by omega)

/-- Exact literal recurrence term at the first matching source degree.
The physical encoded table preserves every previous coefficient bit. -/
theorem actual_DPterm (w c a v : ℕ) (pre post : CoeffTable) (q : Degree)
    (hpre : ∀ p∈pre,p.1≠q) (hc : c<2^w) (hv : v<2^w) (h : c*v+a<2^w) :
    let p:=encodeRow w pre
    let z:=bits w v
    let tail:=encodeRow w post
    let L:=inputLength w p z tail
    ∃ tape : TapeCfg Alphabet Phase Register,∃ t≤termClock w L,∃ r s,
      TrCfg (⟨none,r,s⟩ : Cfg) tape ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w c a p z tail)) tape ∧
      s (.mulAdd .result)=bits w (c*lookup (pre++(q,v)::post) q+a) ∧
      s .row=encodeRow w (pre++(q,v)::post) := by
  intro p z tail L
  obtain ⟨tape,t,ht,r,s,hr,hs,hout,hrow⟩:=coefficient_term_one_tape w c a v hc hv h p tail
  refine ⟨tape,t,ht,r,s,hr,hs,?_,?_⟩
  · rw [lookup_at_split pre post q v hpre]
    exact hout
  · simp [encodeRow,List.flatMap_append,p,tail] at hrow ⊢
    simpa [List.append_assoc] using hrow

end SharpSparseBases.Algorithm.Binary.CoeffTerm
