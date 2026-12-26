module
public import SharpSparseBases.AlgorithmMachineCompactKeyTable
public import SharpSparseBases.AlgorithmMachineCompactBounds

/-! Ordinary tape execution and explicit polynomial bound of compact
canonical key table conversion and real unary key count. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactKeyTable
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase := ⟨.read .next⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem input_bound (b : ℕ) (qs : List Degree) :
    Bounded (input (CompactRow.keysWire b qs) [] [] [] none).stk (CompactRow.keysWire b qs).length := by
  intro k; cases k <;> simp [input,cfg,owners]

def rawLen (b d D : ℕ) : ℕ := D*(b*d+1)+1
def keyMajorant (b d D : ℕ) : ℕ :=
  D*(3*CompactBounds.degreeLen b d+7)+CompactBounds.keysLen b d D+rawLen b d D+7

theorem rawTable_length (b : ℕ) (qs : List Degree) (d D : ℕ)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) :
    (rawTable b qs).length≤rawLen b d D := by
  have hraw : (rawTable b qs).length≤qs.length*(b*d+1)+1 := by
    induction qs with
    | nil=>simp [rawTable,AddressScan.records]
    | cons q qs ih=>
      have hh : rawTable b (q::qs)=true::AddressScan.encodeDegree b q++rawTable b qs :=by
        simp [rawTable,AddressScan.records,List.append_assoc]
      have hq' := Nat.mul_le_mul_left b (hq q (by simp))
      have hi:=ih (by simp at hD;omega) (fun x hx=>hq x (by simp [hx]))
      rw [hh]
      simp only [List.length_cons,List.length_append,AddressScan.encodeDegree_length,Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_comm q.length b]
      omega
  unfold rawLen
  exact hraw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hD) 1)

theorem keyPrice_bound (b : ℕ) (qs : List Degree) (d D : ℕ)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) :
    keyPrice b qs≤keyMajorant b d D := by
  have hh : (qs.map (onePrice b)).sum≤qs.length*(3*CompactBounds.degreeLen b d+7) := by
    induction qs with
    | nil=>simp
    | cons q qs ih=>
      have h₁:=CompactBounds.degreeLen_mono b (hq q (by simp))
      have hi:=ih (by simp at hD;omega) (fun x hx=>hq x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold onePrice CompactBounds.degreeLen at *
      rw [AddressPair.degreeSingle_length]
      omega
  have hk:=CompactBounds.keysWire_bound b d D qs hD hq
  have hr:=rawTable_length b qs d D hD hq
  have hm:=Nat.mul_le_mul_right (3*CompactBounds.degreeLen b d+7) hD
  unfold keyPrice keyMajorant
  omega

def keyClock (b d D : ℕ) : ℕ :=
  let T:=keyMajorant b d D
  let L:=CompactBounds.keysLen b d D
  T*(1+3*(2*(L+3*T)+3))

theorem keys_one_tape (b d D : ℕ) (qs : List Degree)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤keyClock b d D,
      TrCfg (output (CompactRow.keysWire b qs) (rawTable b qs) (List.replicate qs.length false)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (CompactRow.keysWire b qs).length
        (input (CompactRow.keysWire b qs) [] [] [] none)) z := by
  have ht:=encoded_keys b qs
  have hb:=input_bound b qs
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hT⟩
  have h₁:=keyPrice_bound b qs d D hD hq
  have h₂:=CompactBounds.keysWire_bound b d D qs hD hq
  unfold keyClock
  exact Nat.mul_le_mul h₁ (by omega)

private theorem bounded_length (caps q : Degree) (h : BoundedDegree caps q) :
    q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons c cs ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons x xs=>
      have hh : x≤c ∧ BoundedDegree cs xs:=h
      simp [ih _ hh.2]

theorem canonical_keys_one_tape (b : ℕ) (caps : Degree) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤keyClock b caps.length (degrees caps).length,
      TrCfg (output (CompactRow.keysWire b (degrees caps))
        (AddressScan.records (AddressScan.degreeWords b (baseTable caps))) (List.replicate (degrees caps).length false)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (CompactRow.keysWire b (degrees caps)).length
        (input (CompactRow.keysWire b (degrees caps)) [] [] [] none)) z := by
  obtain ⟨z,t,ht,hr,hT⟩:=keys_one_tape b caps.length (degrees caps).length (degrees caps) le_rfl
    (fun q h=>(bounded_length caps q ((mem_degrees caps q).mp h)).le)
  rw [rawTable_source] at hr
  exact ⟨z,t,ht,hr,hT⟩

end SharpSparseBases.Algorithm.Binary.CompactKeyTable
