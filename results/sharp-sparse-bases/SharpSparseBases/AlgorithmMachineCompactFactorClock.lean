module
public import SharpSparseBases.AlgorithmMachineCompactFactor
public import SharpSparseBases.AlgorithmMachineCompactBounds

/-! Polynomial one-tape refinement of the full compact source factor list,
with only one physical key table and one physical factor template per row.
No expanded input action wire is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactFactor
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open CompactBounds

def factorRecordBound (b w d M : ℕ) : ℕ := 2*factorLen b w d M+3
def factorsBound (b w d M F : ℕ) : ℕ := F*factorRecordBound b w d M+1
def priceBound (b w d M D F : ℕ) : ℕ :=
  F*(3*factorLen b w d M+6+rowBound b w d M D)+factorsBound b w d M F+5
def inputBound (b w d M D F : ℕ) : ℕ :=
  factorsBound b w d M F+keysLen b d D+w+2
def compactClock (b w d M D F : ℕ) : ℕ :=
  let n:=priceBound b w d M D F
  let L:=inputBound b w d M D F
  n*(1+4*(2*(L+4*n)+3))

theorem factorRecord_bound (b w d M : ℕ) (f : Factor) (hM : f.length≤M) (hf : ∀ m∈f,m.1.length≤d) :
    (factorRecord b w f).length≤factorRecordBound b w d M := by
  unfold factorRecord factorRecordBound
  rw [record_length]
  have h:=factorWire_bound b w d M f hM hf
  simp only [List.length_nil,mul_zero,add_zero]
  omega

theorem factorsWire_bound (b w d M F : ℕ) (fs : List Factor) (hF : fs.length≤F)
    (hM : ∀ f∈fs,f.length≤M) (hf : ∀ f∈fs,∀ m∈f,m.1.length≤d) :
    (factorsWire b w fs).length≤factorsBound b w d M F := by
  have h : (fs.flatMap (factorRecord b w)).length≤fs.length*factorRecordBound b w d M := by
    induction fs with
    | nil=>simp
    | cons f fs ih=>
      have h₁:=factorRecord_bound b w d M f (hM f (by simp)) (hf f (by simp))
      have h₂:=ih (by simp at hF;omega) (fun g hg=>hM g (by simp [hg])) (fun g hg=>hf g (by simp [hg]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  unfold factorsWire factorsBound
  simp only [List.length_append,List.length_singleton]
  exact Nat.add_le_add_right (h.trans (Nat.mul_le_mul_right _ hF)) 1

theorem onePrice_bound (b w d M D : ℕ) (qs : List Degree) (f : Factor)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) (hM : f.length≤M) (hf : ∀ m∈f,m.1.length≤d) :
    onePrice b w qs f≤3*factorLen b w d M+6+rowBound b w d M D := by
  have h₁:=factorWire_bound b w d M f hM hf
  have h₂:=rowPrice_bound b w d M D f qs hD hq hM hf
  unfold onePrice
  omega

theorem scanPrice_bound (b w d M D F : ℕ) (qs : List Degree) (fs : List Factor)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) (hF : fs.length≤F)
    (hM : ∀ f∈fs,f.length≤M) (hf : ∀ f∈fs,∀ m∈f,m.1.length≤d) :
    scanPrice b w qs fs 0≤priceBound b w d M D F := by
  have h : (fs.map (onePrice b w qs)).sum≤fs.length*(3*factorLen b w d M+6+rowBound b w d M D) := by
    induction fs with
    | nil=>simp
    | cons f fs ih=>
      have h₁:=onePrice_bound b w d M D qs f hD hq (hM f (by simp)) (hf f (by simp))
      have h₂:=ih (by simp at hF;omega) (fun g hg=>hM g (by simp [hg])) (fun g hg=>hf g (by simp [hg]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h₁:=h.trans (Nat.mul_le_mul_right _ hF)
  have h₂:=factorsWire_bound b w d M F fs hF hM hf
  unfold scanPrice priceBound
  omega

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt => trivial

instance : Inhabited Phase := ⟨.read .next⟩

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem physical_input_bound (b w d M D F : ℕ) (qs : List Degree) (fs : List Factor)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d) (hF : fs.length≤F)
    (hM : ∀ f∈fs,f.length≤M) (hf : ∀ f∈fs,∀ m∈f,m.1.length≤d) :
    Bounded (input b w qs (factorsWire b w fs) [] [false,false] none).stk (inputBound b w d M D F) := by
  have h₁:=factorsWire_bound b w d M F fs hF hM hf
  have h₂:=keysWire_bound b d D qs hD hq
  intro k
  cases k with
  | factors=>simp [input,cfg,owners,inputBound];omega
  | saved | dummy=>simp [input,cfg,owners,inputBound]
  | row j=>cases j with
    | keys=>simp [input,cfg,owners,CompactRow.owners,inputBound];omega
    | saved | dummy=>simp [input,cfg,owners,CompactRow.owners,inputBound]
    | entry e=>cases e with
      | source | save | copyWork=>simp [input,cfg,owners,CompactRow.owners,CompactEntry.owners,inputBound]
      | template=>simp [input,cfg,owners,CompactRow.owners,CompactEntry.owners,inputBound];omega
      | term t=>cases t with
        | pair p=>cases p <;> simp [input,cfg,owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputBound]
        | width | coeff | temp=>simp [input,cfg,owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputBound]
        | stream=>simp [input,cfg,owners,CompactRow.owners,CompactEntry.owners,CompactTerm.owners,inputBound]

private theorem bounded_degree_length {caps q : Degree} (h : BoundedDegree caps q) : q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons a as ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons c cs=>simp [ih h.2]

/-- Ordinary single-tape exact compiler from compact physical factor records,
key table and unary width template, with polynomial clock in their natural
source dimensions. The produced expanded action stream is the actual output. -/
theorem encoded_factors_one_tape (b w M : ℕ) (caps : Degree) (fs : List Factor)
    (hM : ∀ f∈fs,f.length≤M) (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length) :
    let d:=caps.length
    let D:=(degrees caps).length
    let F:=fs.length
    let L:=inputBound b w d M D F
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤compactClock b w d M D F,
      TrCfg (output b w (degrees caps) (factorsWire b w fs.reverse)
        (AddressAction.actionsWire b w (AddressAction.factorActions caps fs))) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape L (input b w (degrees caps) (factorsWire b w fs.reverse) [] [false,false] none)) z := by
  dsimp only
  have hq (q : Degree) (hq : q∈degrees caps) : q.length≤caps.length :=
    (bounded_degree_length ((mem_degrees caps q).mp hq)).le
  have hMr : ∀ f∈fs.reverse,f.length≤M := by simpa using hM
  have hfr : ∀ f∈fs.reverse,∀ m∈f,m.1.length≤caps.length := by
    intro f hF m hm
    exact (hf f (by simpa using hF) m hm).le
  have ht:=encoded_factors b w caps fs none hf
  have hB:=physical_input_bound b w caps.length M (degrees caps).length fs.length
    (degrees caps) fs.reverse le_rfl hq (by simp) hMr hfr
  have hp:=scanPrice_bound b w caps.length M (degrees caps).length fs.length
    (degrees caps) fs.reverse le_rfl hq (by simp) hMr hfr
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hT⟩
  unfold compactClock
  dsimp only
  rw [Nat.mul_comm (scanPrice b w (degrees caps) fs.reverse 0) 4]
  gcongr

end SharpSparseBases.Algorithm.Binary.CompactFactor
