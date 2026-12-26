module
public import SharpSparseBases.AlgorithmMachineCoeffSpecs

/-! # Standard one-tape prepared coefficient-row entry evaluator.
All terms are processed by one finite machine; the input contains the
explicit prepared address stream. Polynomial bound includes stream length
and the actual physical row and word size. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoop
open Turing Turing.TM2to1
open CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase := ⟨.done⟩
def phaseCode : Phase→CoeffLoad.Phase ⊕ (CoeffTerm.Phase ⊕ (CoeffRestart.Phase ⊕ (Bool)))
  | .load p=>.inl p | .term p=>.inr (.inl p)
  | .restart p=>.inr (.inr (.inl p)) | .reset=>.inr (.inr (.inr false))
  | .done=>.inr (.inr (.inr true))
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [phaseCode]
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

def inputLength (w : ℕ) (row : List Bool) (qs : List TermSpec) :=
  row.length+w+(encodedStream w qs).length

theorem input_bound (w a : ℕ) (row : List Bool) (qs : List TermSpec) :
    Bounded (input w a row qs).stk (inputLength w row qs) := by
  intro b
  cases b with
  | stream=>simp [input,owners,inputLength]
  | core k=>
    cases k with
    | row=>simp [input,owners,CoeffLoad.coreOwners,inputLength]; omega
    | mulAdd j=>
      cases j with
      | running=>simp [input,owners,CoeffLoad.coreOwners,inputLength,bits_length]; omega
      | mul l=>cases l <;> simp [input,owners,CoeffLoad.coreOwners,inputLength]
      | _=>simp [input,owners,CoeffLoad.coreOwners,inputLength]
    | _=>simp [input,owners,CoeffLoad.coreOwners,inputLength]

theorem packetLength (skip w : ℕ) (word : List Bool) :
    (CoeffLoad.packet skip w word).length=skip+w+2*word.length+4 := by
  have h : ∀ xs : List Bool,(CoeffLoad.bitField xs).length=2*xs.length+1 := by
    intro xs
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp [CoeffLoad.bitField,ih];omega
  simp [CoeffLoad.packet,CoeffLoad.unaryField,h]
  omega

theorem encodedStream_length (w : ℕ) (row : List Bool) (qs : List TermSpec)
    (hq : ∀ q∈qs,q.Valid w row) :
    (encodedStream w qs).length≤qs.length*(row.length+3*w+4)+1 := by
  induction qs with
  | nil=>simp [encodedStream]
  | cons q qs ih=>
    have hpre : q.pre.length≤row.length := by
      have h:=(hq q (by simp)).1
      rw [h]
      simp
    have ht:=ih (fun p hp=>hq p (by simp [hp]))
    simp [encodedStream,packetLength,bits_length,Nat.add_mul]
    omega

def loopClock (w L m : ℕ) : ℕ :=
  let t:=m*(3*L+20*w^2+35*w+27)+3
  t*(1+4*(2*(L+t*4)+3))

theorem prepared_loop_one_tape (w a : ℕ) (row : List Bool) (qs : List TermSpec)
    (hq : ∀ q∈qs,q.Valid w row) (h : a+termSum qs<2^w) :
    let L:=inputLength w row qs
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤loopClock w L qs.length,
      TrCfg (output row w (a+termSum qs)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w a row qs)) z := by
  intro L
  obtain ⟨n,hn,ht⟩:=full_prepared_loop w a row qs hq h
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound w a row qs)) _ 4 (input_bound w a row qs) stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hs⟩
  have hL : row.length≤L := by unfold L inputLength;omega
  have hn' : n≤qs.length*(3*L+20*w^2+35*w+27)+3 := by
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  unfold loopClock
  exact Nat.mul_le_mul hn' (by omega)

theorem actual_coeffStep_one_tape (w : ℕ) (prev : CoeffTable) (caps q : Degree) (f : Factor)
    (hQ : BoundedDegree caps q) (hc : ∀ m∈f,m.2<2^w) (hp : ∀ p∈prev,p.2<2^w)
    (hfit : lookup (coeffStep caps f prev) q<2^w) :
    let qs:=makeSpecs w prev q f
    let row:=encodeRow w prev
    let L:=inputLength w row qs
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤loopClock w L qs.length,
      TrCfg (output row w (lookup (coeffStep caps f prev) q)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w 0 row qs)) z := by
  intro qs row L
  have he : lookup (coeffStep caps f prev) q=termSum qs := by
    unfold coeffStep
    rw [lookup_mapped _ ((mem_degrees caps q).mpr hQ),makeSpecs_sum]
    rfl
  have h' : 0+termSum qs<2^w := by rw [←he,zero_add];exact hfit
  obtain ⟨z,t,ht,hr,hs⟩:=prepared_loop_one_tape w 0 row qs (makeSpecs_valid w prev q f hc hp) h'
  exact ⟨z,t,ht,by simpa [←he] using hr,hs⟩

end SharpSparseBases.Algorithm.Binary.CoeffLoop
