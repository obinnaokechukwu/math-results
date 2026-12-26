module
public import SharpSparseBases.AlgorithmMachineTwoJobPack
public import SharpSparseBases.AlgorithmTwoWeightWidth
public import SharpSparseBases.AlgorithmMachineRawScoreLoop

/-! Literal h2 jobs for the integer-normalized score. Every job has
denominator one and the common actual DP width. The positive and
negative accumulators are exact source integer counts. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCountJobs
open RawScoreLoop
open TwoFactorRowsBounds
open Turing ConditionalTM2
variable {N : ℕ}

inductive Kind (N:ℕ) | first (x : Fin N→ColumnKind) | pair (x y : Fin N→ColumnKind)
def raw (_l : ℕ) (f : Fin N→ℕ) (x : Kind N) : List (TwoPlanList.Kind×ℕ) :=
  match x with | .first x=>firstInputs f x | .pair x y=>pairInputs f x y
def factors (l : ℕ) (f : Fin N→ℕ) (x : Kind N) : List Factor :=
  match x with
  | .first x=>List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j)
  | .pair x y=>List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)
def caps (l k : ℕ) (x : Kind N) : Degree :=
  match x with | .first _=>[l,k-1] | .pair _ _=>[l,k-1,k-1]
def coefficient (l k : ℕ) (f : Fin N→ℕ) (x : Kind N) : ℕ :=
  match x with | .first x=>firstTwoCoefficient l k f x | .pair x y=>pairTwoCoefficient l k f x y
def width (N B : ℕ) : ℕ := htwoCoefficientWidth N B
def job (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) : Job :=
  ⟨caps l k x,factors l f x,width N B,B+2,B*B+2*B,4*(l+1),caps l k x,
    V-width N B,weight,0,sign⟩
def rawFields (B V l k weight : ℕ) (x : Kind N) : Fin 12→List Bool :=
  let w:=width N B
  ![OdometerInit.capsWire (caps l k x),[false],bits w 0,[false],[],[false,false],
    AddressPair.degreeSingle w (caps l k x),[false],List.replicate w false,
    List.replicate (V-w) false,(bits (w+(V-w)) weight).reverse,[]]

theorem factors_length (l : ℕ) (f : Fin N→ℕ) (x : Kind N) : (factors l f x).length=N := by cases x <;> simp [factors]
theorem raw_exact (l : ℕ) (f : Fin N→ℕ) (x : Kind N) :
    (raw l f x).map (TwoFactorRows.factor l)=factors l f x := by
  cases x <;> simp [raw,firstInputs,pairInputs,List.map_ofFn,Function.comp_def,TwoFactorRows.factor,factors]
theorem job_width (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) :
    (job B V l k weight sign f x).width=width N B := by
  simp [job,Job.width,FactorLoop.commonWidth,factors_length,width,htwoCoefficientWidth]
theorem accWidth (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N)
    (hV : width N B≤V) : (job B V l k weight sign f x).accWidth=V := by
  rw [Job.accWidth,job_width];change width N B+(V-width N B)=V;omega
theorem width_fit (N B : ℕ) (hN : 0<N) : B*B+2*B<width N B := by
  unfold width htwoCoefficientWidth
  have h:=Nat.le_mul_of_pos_left (B+2+(B*B+2*B)) hN
  omega

theorem payload_exact (B l : ℕ) (f : Fin N→ℕ) (x : Kind N) :
    TwoJobPack.payload (width N B) l (raw l f x)=
      CompactFactor.factorsWire (width N B) (width N B) (factors l f x).reverse := by
  simp [TwoJobPack.payload,raw_exact]

theorem fields_exact (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) :
    TwoJobPack.actualFields (width N B) l (raw l f x) (rawFields B V l k weight x)=
      (job B V l k weight sign f x).fields := by
  funext j
  fin_cases j <;> simp [TwoJobPack.actualFields,rawFields,Job.fields,Job.accWidth,Job.width,FactorLoop.commonWidth,factors_length,width,htwoCoefficientWidth,job,Function.update]
  exact payload_exact B l f x

theorem job_value (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) :
    (job B V l k weight sign f x).value=coefficient l k f x := by
  cases x <;> rfl
theorem job_contribution (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) :
    (job B V l k weight sign f x).contribution [1]=weight*coefficient l k f x := by
  unfold Job.contribution Job.magnitude
  rw [job_value]
  simp [job,otherDen]

theorem valid_job (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N)
    (hN : 0<N) (hf : ∀ j,f j+l≤B) (hk : k≤B+1)
    (hV : width N B≤V) (hweight : weight<2^V) :
    (job B V l k weight sign f x).Valid [1] := by
  have hw:=width_fit N B hN
  have hb : B<2^(width N B):=by have hp:=pow_two_ge_succ (width N B);omega
  have hl : l≤B := by obtain ⟨j⟩ : Nonempty (Fin N):=⟨⟨0,hN⟩⟩;have hh:=hf j;omega
  have hpow : 2^(B+1)≤2^(width N B):=Nat.pow_le_pow_right (by decide) (by omega)
  let J:=job B V l k weight sign f x
  have hacc : J.accWidth=V:=accWidth B V l k weight sign f x hV
  have hcap : ∀ a∈J.caps,a<2^J.b := by
    cases x <;> simp [J,job,caps] <;> omega
  have hfit : ∀ F∈J.factors, F.length≤2^J.T ∧
      (∀ m∈F,m.1.length=J.caps.length ∧ (∀ a∈m.1,a<2^J.b) ∧ m.2≤2^J.W) ∧ F.length≤J.M := by
    intro F hmem
    cases x with
    | first x=>
      change F∈List.ofFn (fun j=>firstMultiplicityFactor l (f j) (x j)) at hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨j,rfl⟩:=hmem
      obtain ⟨hL,hM⟩:=firstMultiplicityFactor_inputFits l (f j) B (hf j) (x j)
      refine ⟨hL,?_,?_⟩
      · intro m hm
        have h:=hM m hm
        exact ⟨h.1,fun a ha=>(h.2.1 a ha).trans_le hpow,h.2.2⟩
      · have h:=(firstMultiplicityFactor_shape l (f j) (x j)).1
        change (firstMultiplicityFactor l (f j) (x j)).length≤4*(l+1)
        omega
    | pair x y=>
      change F∈List.ofFn (fun j=>pairMultiplicityFactor l (f j) (x j) (y j)) at hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨j,rfl⟩:=hmem
      obtain ⟨hL,hM⟩:=pairMultiplicityFactor_inputFits l (f j) B (hf j) (x j) (y j)
      refine ⟨hL,?_,(pairMultiplicityFactor_shape l (f j) (x j) (y j)).1⟩
      intro m hm
      have h:=hM m hm
      exact ⟨h.1,fun a ha=>(h.2.1 a ha).trans_le hpow,h.2.2⟩
  refine ⟨hcap,fun F hF m hm=>⟨((hfit F hF).2.1 m hm).1,((hfit F hF).2.1 m hm).2.1⟩,?_,fun F hF=>(hfit F hF).1,
    fun F hF m hm=>((hfit F hF).2.1 m hm).2.2,fun F hF=>(hfit F hF).2.2,?_,?_,?_,?_⟩
  · cases x <;> simp [job,caps,BoundedDegree]
  · rw [hacc];exact hweight
  · rw [hacc];simp;have hv:0<V:=by unfold width htwoCoefficientWidth at hV;omega
    have hp:=pow_two_ge_succ V;omega
  · simp [job]
  · rw [hacc];simp [Job.magnitude,job,otherDen];exact hweight

theorem raw_packet (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N)
    (tail : List Bool) (hN : 0<N) (hf : ∀ j,f j+l≤B) :
    ∃ t ≤ N*onePoly (width N B) l+5+FieldPacketWriter.size (job B V l k weight sign f x).fields 12+3,
    Ticks (TM2.step (TwoJobPack.machine sign)) t
      (TwoJobPack.input (width N B) l (raw l f x) (rawFields B V l k weight x) tail)
      (TwoJobPack.output sign (width N B) l (raw l f x) (rawFields B V l k weight x) tail) ∧
    (TwoJobPack.output sign (width N B) l (raw l f x) (rawFields B V l k weight x) tail).stk (.writer none)=
      (job B V l k weight sign f x).wire++tail := by
  have hraw : ∀ a∈raw l f x,a.2+l≤B := by
    intro a ha
    cases x <;> simp [raw,firstInputs,pairInputs,List.mem_ofFn] at ha <;> obtain ⟨j,rfl⟩:=ha <;> exact hf j
  obtain ⟨t,ht,h⟩:=TwoJobPack.encoded_job sign (width N B) l B (raw l f x)
    (rawFields B V l k weight x) tail (width_fit N B hN) hraw
  have hlen : (raw l f x).length=N:=by cases x <;> simp [raw,firstInputs,pairInputs]
  rw [hlen,fields_exact B V l k weight sign f x] at ht
  refine ⟨t,ht,h,?_⟩
  simp [TwoJobPack.output,TwoJobPack.owners,FieldPacketWriter.output,FieldPacket.owners,Job.wire,fields_exact B V l k weight sign f x,job]

end SharpSparseBases.Algorithm.Binary.TwoCountJobs
