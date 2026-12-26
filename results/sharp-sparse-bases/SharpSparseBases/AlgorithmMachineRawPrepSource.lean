module
public import SharpSparseBases.AlgorithmMachineRawCompactPrep
public import SharpSparseBases.AlgorithmMachineCompactFactorClock

/-! Source bounded queried coefficient, exact physical first-match
success and polynomial standard ordinary raw preparation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawCompactPrep
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

theorem bounded_info (b : ℕ) (caps q : Degree) (hc : ∀ x∈caps,x<2^b) (h : BoundedDegree caps q) :
    q.length=caps.length ∧ ∀ x∈q,x<2^b := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons c cs ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons x xs=>
      have hh : x≤c ∧ BoundedDegree cs xs:=h
      have hs:=ih xs (fun t ht=>hc t (by simp [ht])) hh.2
      refine ⟨by simp [hs.1],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact lt_of_le_of_lt hh.1 (hc c (by simp))
      · exact hs.2 y hy

theorem split_exists (q : Degree) (prev : CoeffTable) (h : q∈prev.map Prod.fst) :
    ∃ s : CoeffLoop.Split,CoeffLoop.splitTable q prev=some s := by
  induction prev with
  | nil=>simp at h
  | cons p ps ih=>
    obtain ⟨x,v⟩:=p
    by_cases hx:x=q
    · subst x;exact ⟨⟨[],v,ps⟩,by simp [CoeffLoop.splitTable]⟩
    · have hh : q∈ps.map Prod.fst:=by
        simp only [List.map_cons,List.mem_cons] at h
        rcases h with he|he
        · exact False.elim (hx he.symm)
        · exact he
      obtain ⟨s,hs⟩:=ih hh
      exact ⟨{s with pre:=(x,v)::s.pre},by simp [CoeffLoop.splitTable,hx,hs]⟩

theorem split_first (q : Degree) (prev : CoeffTable) (s : CoeffLoop.Split)
    (h : CoeffLoop.splitTable q prev=some s) : ∀ p∈s.pre,p.1≠q := by
  induction prev generalizing s with
  | nil=>simp [CoeffLoop.splitTable] at h
  | cons p ps ih=>
    obtain ⟨x,v⟩:=p
    rw [CoeffLoop.splitTable] at h
    by_cases hx:x=q
    · simp [hx] at h
      subst s
      simp
    · rw [ite_eq_right hx] at h
      cases ht : CoeffLoop.splitTable q ps with
      | none=>simp [ht] at h
      | some t=>
        simp [ht] at h;subst s
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hx
        · exact ih t ht p hp

theorem prep_output_fields (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (s : CoeffLoop.Split) (hs : CoeffLoop.splitTable q (baseTable caps)=some s) :
    (output b w caps fs q).var=some true ∧
    (output b w caps fs q).stk (.prep .table)=CompactPrep.rawTable b caps ∧
    (output b w caps fs q).stk (.prep .count)=List.replicate (degrees caps).length false ∧
    (output b w caps fs q).stk (.prep CompactPrep.widthBank)=List.replicate w false ∧
    (output b w caps fs q).stk (.prep .offset)=List.replicate (s.pre.length*w) false ∧
    (output b w caps fs q).stk (.prep .dpWire)=FactorLoop.rawDPWire w caps fs := by
  have h : AddressScan.expected q (baseTable caps)=(true,s.pre.length):=by simp [AddressScan.expected,hs]
  simp [output,owners,CompactPrep.output,CompactPrep.bags,CompactPrep.rawTable,CompactPrep.unaryD,
    CompactPrep.widthBank,CompactPrep.coreOut,CompactFactor.output,CompactFactor.owners,CompactRow.owners,
    CompactEntry.owners,AddressScan.output,AddressScan.stride,h]

theorem encoded_source_prep (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : BoundedDegree caps q) :
    ∃ s : CoeffLoop.Split,CoeffLoop.splitTable q (baseTable caps)=some s ∧
      baseTable caps=s.pre++(q,s.value)::s.post ∧ (∀ p∈s.pre,p.1≠q) ∧
      ∃ n≤rawPrice b w caps fs q,Ticks (TM2.step machine) n
        (input b w caps fs q) (output b w caps fs q) := by
  have hqInfo:=bounded_info b caps q hc hq
  have hp : ∀ p∈baseTable caps,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b := by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp
    have hh:=bounded_info b caps x hc ((mem_degrees caps x).mp hx)
    exact ⟨hh.1.trans hqInfo.1.symm,hh.2⟩
  obtain ⟨s,hs⟩:=split_exists q (baseTable caps) (by
    rw [AddressAction.base_keys];exact (mem_degrees caps q).mpr hq)
  exact ⟨s,hs,(CoeffLoop.splitTable_some _ _ _ hs).1,split_first _ _ _ hs,
    encoded_raw_prep b w caps fs q hc hf hqInfo.2 hp⟩

instance : Inhabited Phase := ⟨.odo (.init .next)⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputLen (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : ℕ :=
  OdometerFromCaps.inputWidth b caps + (CompactFactor.factorsWire b w fs.reverse).length +
    w + (AddressPair.degreeSingle b q).length + 3

theorem input_bound (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) :
    Bounded (input b w caps fs q).stk (inputLen b w caps fs q) := by
  intro k
  cases k with
  | odo j=>
    change ((Function.update (OdometerFromCaps.input b caps).stk (.loop .final) []) j).length≤_
    by_cases hj:j=.loop .final
    · subst j;simp
    · rw [Function.update_of_ne hj]
      have h:=OdometerFromCaps.physical_input_bound b caps j
      unfold inputLen;omega
  | prep j=>
    change ((Function.update (CompactPrep.input b w caps fs q).stk CompactPrep.keysBank
      ((OdometerFromCaps.input b caps).stk (.loop .final))) j).length≤_
    by_cases hj:j=CompactPrep.keysBank
    · subst j
      simp [Function.update_self,OdometerFromCaps.input,OdometerFromCaps.owners,OdometerLoop.owners,inputLen]
    · rw [Function.update_of_ne hj]
      cases j with
      | core k=>cases k with
        | row l=>cases l with
          | keys=>exact False.elim (hj rfl)
          | entry m=>cases m with
            | template=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,CompactEntry.owners,inputLen];omega
            | term n=>cases n with
              | stream=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                  CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputLen]
              | pair p=>cases p <;> simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                  CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputLen]
              | coeff | width | temp=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                  CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputLen]
            | source | save | copyWork=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,CompactEntry.owners,inputLen]
          | saved | dummy=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
                CompactFactor.cfg,CompactFactor.owners,CompactRow.owners,inputLen]
        | factors=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
              CompactFactor.cfg,CompactFactor.owners,inputLen];omega
        | saved | dummy=>simp [CompactPrep.input,CompactPrep.bags,CompactPrep.coreInput,CompactFactor.input,
              CompactFactor.cfg,CompactFactor.owners,inputLen]
      | dpWire=>simp [CompactPrep.input,CompactPrep.bags,inputLen]
      | queryWord=>simp [CompactPrep.input,CompactPrep.bags,inputLen];omega
      | keyScratch j | addrScratch j | queryScratch j=>simp [CompactPrep.input,CompactPrep.bags,inputLen]
      | table | count | offset | queryWidth | queryReverse | queryFlat | copyWork=>simp [CompactPrep.input,CompactPrep.bags,inputLen]

def rawClock (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : ℕ :=
  let n:=rawPrice b w caps fs q
  n*(1+4*(2*(inputLen b w caps fs q+4*n)+3))

theorem raw_prep_one_tape (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : BoundedDegree caps q) :
    ∃ s : CoeffLoop.Split,CoeffLoop.splitTable q (baseTable caps)=some s ∧
      ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤rawClock b w caps fs q,
      TrCfg (output b w caps fs q) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLen b w caps fs q) (input b w caps fs q)) z := by
  obtain ⟨s,hs,_,_,n,hn,ht⟩:=encoded_source_prep b w caps fs q hc hf hq
  have hB:=input_bound b w caps fs q
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨s,hs,z,t,ht'.trans ?_,hr,hT⟩
  unfold rawClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.RawCompactPrep
