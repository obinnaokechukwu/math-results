module
public import SharpSparseBases.AlgorithmMachineCoeffLoad

/-! # Physical finite fixed-field packet parser
This is the same verified ScorePacket controller at twelve fields.
Each field contains the reverse of the actual target bits; a marker
and one bit are consumed in two transitions, the bit is pushed into
its unique bank. A false field terminator advances the finite index.
The parser retains the unconsumed stream suffix and never uses a free
list load or index operation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FieldPacket
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

abbrev Bank := Option (Fin 12)
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | marker (i : Fin 12) | bit (i : Fin 12) | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def next (i : Fin 12) : Phase := if h:i.val+1<12 then .marker ⟨i.val+1,h⟩ else .done
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .marker i=>.pop none (fun _ x=>x) (.goto fun
      | some true=>.bit i | some false=>next i | none=>.error)
  | .bit i=>.pop none (fun _ x=>x) (.branch Option.isSome
      (.push (some i) (fun x=>x.getD false) (go (.marker i))) (go .error))
  | .done | .error=>.halt
def owners (fields : Fin 12→List Bool) (stream : List Bool) : ∀ b,List (Alphabet b)
  | none=>stream | some i=>fields i
def cfg (p : Option Phase) (r : Register) (fields : Fin 12→List Bool) (stream : List Bool) : Cfg :=
  ⟨p,r,owners fields stream⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem marker_step (i : Fin 12) (fields : Fin 12→List Bool) (stream : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.marker i)) r fields (true::stream))=
      some (cfg (some (.bit i)) (some true) fields stream) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bit_step (i : Fin 12) (fields : Fin 12→List Bool) (stream : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some (.bit i)) r fields (a::stream))=
      some (cfg (some (.marker i)) (some a) (Function.update fields i (a::fields i)) stream) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k
  cases k with
  | none=>rfl
  | some k=>
    by_cases h:k=i
    · subst k; simp [owners]
    · rw [Function.update_of_ne (fun e=>h (Option.some.inj e)),Function.update_of_ne (by intro e;cases e)]
      simp [owners,Function.update_of_ne h]

set_option linter.unusedSimpArgs false in
private theorem marker_end (i : Fin 12) (fields : Fin 12→List Bool) (stream : List Bool) (r : Register) :
    TM2.step machine (cfg (some (.marker i)) r fields (false::stream))=
      some (cfg (some (next i)) (some false) fields stream) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem field_run (i : Fin 12) (word : List Bool) (fields : Fin 12→List Bool) (tail : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) (2*word.length)
      (cfg (some (.marker i)) r fields (CoeffLoad.bitField word++tail))
      (cfg (some (.marker i)) r' (Function.update fields i (word.reverse++fields i)) (false::tail)) := by
  induction word generalizing r fields with
  | nil=>
    have he:Function.update fields i (List.reverse []++fields i)=fields:=by simp
    rw [he]
    exact ⟨r,.nil _⟩
  | cons a word ih=>
    obtain ⟨r',ht⟩:=ih (Function.update fields i (a::fields i)) (some a)
    have h₁:=marker_step i fields (a::(CoeffLoad.bitField word++tail)) r
    have h₂:=bit_step i fields (CoeffLoad.bitField word++tail) a (some true)
    have hs:=Ticks.cons h₁ (Ticks.cons h₂ ht)
    simp only [Function.update_self,Function.update_idem] at hs
    refine ⟨r',?_⟩
    rw [show 2*(a::word).length=2*word.length+1+1 by simp;omega]
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using hs

theorem read_field (i : Fin 12) (word : List Bool) (fields : Fin 12→List Bool) (tail : List Bool)
    (r : Register) (h : fields i=[]) :
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg (some (.marker i)) r fields (CoeffLoad.bitField word.reverse++tail))
      (cfg (some (next i)) (some false) (Function.update fields i word) tail) := by
  obtain ⟨r',ht⟩:=field_run i word.reverse fields tail r
  simp only [List.reverse_reverse,List.length_reverse,h,List.append_nil] at ht
  exact ticks_join ht (ticks_one (marker_end i (Function.update fields i word) tail r'))

def wire (fields : Fin 12→List Bool) : List Bool :=
  (List.ofFn fun i=>CoeffLoad.bitField (fields i).reverse).flatten

def filled (fields : Fin 12→List Bool) (n : ℕ) : Fin 12→List Bool :=
  fun k=>if k.val<n then fields k else []
theorem filled_zero (fields : Fin 12→List Bool) : filled fields 0=fun _=>[] := by funext k;simp [filled]
theorem filled_full (fields : Fin 12→List Bool) : filled fields 12=fields := by funext k;simp [filled,k.isLt]
theorem filled_next (fields : Fin 12→List Bool) (i : Fin 12) :
    Function.update (filled fields i.val) i (fields i)=filled fields (i.val+1) := by
  funext k
  by_cases h:k=i
  · subst k;simp [filled]
  · rw [Function.update_of_ne h]
    unfold filled
    have hn:k.val≠i.val:=fun e=>h (Fin.ext e)
    have he : k.val < i.val ↔ k.val < i.val+1:=by omega
    apply if_congr he <;> rfl

def suffix (fields : Fin 12→List Bool) (i : ℕ) : List Bool :=
  ((List.ofFn fun k=>CoeffLoad.bitField (fields k).reverse).drop i).flatten
theorem suffix_zero (fields : Fin 12→List Bool) : suffix fields 0=wire fields := rfl
theorem suffix_full (fields : Fin 12→List Bool) : suffix fields 12=[] := by simp [suffix]
theorem suffix_step (fields : Fin 12→List Bool) (i : Fin 12) :
    suffix fields i.val=CoeffLoad.bitField (fields i).reverse++suffix fields (i.val+1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by simp)]
  simp only [List.flatten_cons,List.getElem_ofFn]
theorem bitField_length (l : List Bool) : (CoeffLoad.bitField l).length=2*l.length+1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [CoeffLoad.bitField,List.length_cons,ih];omega

theorem read_all (fields : Fin 12→List Bool) (tail : List Bool) (r : Register) :
    Ticks (TM2.step machine) ((wire fields).length+1)
      (cfg (some (.marker 0)) r (fun _=>[]) (wire fields++tail))
      (cfg none (some false) fields tail) := by
  have H : ∀ i : Fin 12,∀ r : Register,
      Ticks (TM2.step machine) (suffix fields i.val).length
      (cfg (some (.marker i)) r (filled fields i.val) (suffix fields i.val++tail))
      (cfg (some .done) (some false) fields tail) := by
    intro i
    induction i using Fin.reverseInduction with
    | last=>
      intro r
      have h:=read_field (Fin.last 11) (fields (Fin.last 11)) (filled fields 11) tail r
        (by simp [filled])
      change Ticks (TM2.step machine) _ _ (cfg (some (next (Fin.last 11))) (some false) (Function.update (filled fields (Fin.last 11).val) (Fin.last 11) (fields (Fin.last 11))) tail) at h
      rw [filled_next] at h
      rw [suffix_step]
      change Ticks (TM2.step machine) (CoeffLoad.bitField (fields (Fin.last 11)).reverse++suffix fields 12).length (cfg (some (.marker (Fin.last 11))) r (filled fields 11) ((CoeffLoad.bitField (fields (Fin.last 11)).reverse++suffix fields 12)++tail)) _
      rw [suffix_full,List.append_nil,bitField_length,List.length_reverse]
      change Ticks (TM2.step machine) _ _ (cfg (some (next (Fin.last 11))) (some false) (filled fields 12) tail) at h
      simpa [next,filled_full] using h
    | cast i ih=>
      intro r
      have h:=read_field i.castSucc (fields i.castSucc) (filled fields i.val)
        (suffix fields (i.val+1)++tail) r (by simp [filled])
      have hn:next i.castSucc=.marker i.succ := by
        have hi:i.val+1<12:=by omega
        simp [next,Fin.succ,Fin.castSucc,hi]
      change Ticks (TM2.step machine) _ _ (cfg (some (next i.castSucc)) (some false) (Function.update (filled fields i.castSucc.val) i.castSucc (fields i.castSucc)) (suffix fields (i.val+1)++tail)) at h
      rw [hn,filled_next] at h
      have hh:=ticks_join h (ih (some false))
      rw [suffix_step,List.length_append,bitField_length,List.length_reverse,List.append_assoc]
      exact hh
  have h:=H 0 r
  change Ticks (TM2.step machine) (suffix fields 0).length (cfg (some (.marker 0)) r (filled fields 0) (suffix fields 0++tail)) _ at h
  rw [filled_zero,suffix_zero] at h
  have hh : TM2.step machine (cfg (some .done) (some false) fields tail)=
      some (cfg none (some false) fields tail) := rfl
  exact ticks_join h (ticks_one hh)

end SharpSparseBases.Algorithm.Binary.FieldPacket
