module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopSource
import Mathlib.Tactic

/-! Explicit uniform polynomial for raw coefficient jobs, including
raw cap odometer, compact factor/address construction, real physical
denominator and DP arithmetic, packet read and scratch retirement.
The shared scalar parameter bounds actual source dimensions, widths,
number of degree states, monomials, factors and terms. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop

def prepMajorant (b w M S d D F:ℕ):ℕ:=
  (3*S+8*d+4)+(D*(100*(b+1)*(S+3*d+1)+20+2*(S+3*d+1)+4+CompactBounds.keyLen b d)+2)+
  1+RawCompactPrep.prepBound b w d M D F+1
theorem prep_bound (b w M F : ℕ) (caps:Degree):
    RawCompactPrep.totalBound b w M caps F=
      prepMajorant b w M caps.sum caps.length (degrees caps).length F := by
  unfold RawCompactPrep.totalBound OdometerFromCaps.totalPrice OdometerFromCaps.initPrice OdometerLoop.enumPrice prepMajorant OdometerLoop.serialBound OdometerLoop.stateWidth
  omega

theorem prepMajorant_mono (b w M S d D F b' w' M' S' d' D' F':ℕ)
    (hb:b≤b') (hw:w≤w') (hM:M≤M') (hS:S≤S') (hd:d≤d') (hD:D≤D') (hF:F≤F'):
    prepMajorant b w M S d D F≤prepMajorant b' w' M' S' d' D' F':=by
  unfold prepMajorant RawCompactPrep.prepBound RawCompactPrep.actionTotal RawCompactPrep.perTick
    RawCompactPrep.actionBudget RawCompactPrep.perTerm RawCompactPrep.queryBound RawCompactPrep.actionCount
    RawCompactPrep.sourceActionLen RawCompactPrep.outputLen RawCompactPrep.packetLen
    AddressAction.rawActionMajorant AddressAction.rawTermMajorant
    CompactKeyTable.keyMajorant CompactKeyTable.rawLen
    CompactFactor.priceBound CompactFactor.factorsBound CompactFactor.factorRecordBound
    CompactBounds.factorLen CompactBounds.rowBound CompactBounds.monomialLen CompactBounds.keyLen
    CompactBounds.keysLen CompactBounds.degreeLen CompactEntry.onePrice
  dsimp only [RawCompactPrep.actionCount,CompactBounds.keyLen,CompactBounds.factorLen,CompactBounds.degreeLen,CompactBounds.monomialLen]
  gcongr

def scoreMajorant (b w p M S d D F J:ℕ):ℕ:=
  let v:=w+p
  prepMajorant b w M S d D F+1+
    (3*(J*(2*v+2)+1)+J+5+J*(20*v^2+21*v+9)+2*v+7)+
    (D*(2*w+3)+FactorLoop.factorMajorant w D M F+2*(D*w)+3*w+12+
      (2*w+p+4)+(20*v^2+26*v+11)+1)+1
theorem scoreMajorant_eq (j:Job) (ds:List ℕ):
    j.scoreBound ds=scoreMajorant j.b j.width j.pad j.M j.caps.sum j.caps.length (degrees j.caps).length j.factors.length ds.length:=by
  unfold Job.scoreBound RawScore.rawScoreBound
  rw [prep_bound]
  rfl
theorem scoreMajorant_mono (b w p M S d D F J b' w' p' M' S' d' D' F' J':ℕ)
    (hb:b≤b') (hw:w≤w') (hp:p≤p') (hM:M≤M') (hS:S≤S') (hd:d≤d') (hD:D≤D') (hF:F≤F') (hJ:J≤J'):
    scoreMajorant b w p M S d D F J≤scoreMajorant b' w' p' M' S' d' D' F' J':=by
  unfold scoreMajorant FactorLoop.factorMajorant FactorLoop.rowMajorant
  have h:=prepMajorant_mono b w M S d D F b' w' M' S' d' D' F' hb hw hM hS hd hD hF
  dsimp only
  gcongr

def inputMajorant (b w p M S d F J:ℕ):ℕ:=
  S+2*d+b+3+CompactFactor.factorsBound b w d M F+w+CompactBounds.degreeLen b d+3+
    (w+p)+J+(J*(2*(w+p)+2)+1)+w+p+1
theorem inputMajorant_eq (j:Job) (ds:List ℕ):
    RawScore.rawInputBound j.b j.width j.pad j.M j.caps j.factors.length ds.length=
      inputMajorant j.b j.width j.pad j.M j.caps.sum j.caps.length j.factors.length ds.length:=by
  unfold RawScore.rawInputBound RawCompactPrep.rawInputBound OdometerFromCaps.inputWidth inputMajorant
  omega
theorem inputMajorant_mono (b w p M S d F J b' w' p' M' S' d' F' J':ℕ)
    (hb:b≤b') (hw:w≤w') (hp:p≤p') (hM:M≤M') (hS:S≤S') (hd:d≤d') (hF:F≤F') (hJ:J≤J'):
    inputMajorant b w p M S d F J ≤ inputMajorant b' w' p' M' S' d' F' J':=by
  unfold inputMajorant CompactFactor.factorsBound CompactFactor.factorRecordBound CompactBounds.factorLen
    CompactBounds.monomialLen CompactBounds.degreeLen
  gcongr

def Job.DimBounds (j:Job) (ds:List ℕ) (s:ℕ):Prop:=
  j.b≤s ∧ j.width≤s ∧ j.pad≤s ∧ j.M≤s ∧ j.caps.sum≤s ∧ j.caps.length≤s ∧
  (degrees j.caps).length≤s ∧ j.factors.length≤s ∧ ds.length≤s
def scalarScore (s:ℕ):ℕ:=scoreMajorant s s s s s s s s s
def scalarInput (s:ℕ):ℕ:=inputMajorant s s s s s s s s
theorem scalar_score_bound (j:Job) (ds:List ℕ) (s:ℕ) (h:j.DimBounds ds s):
    j.scoreBound ds≤scalarScore s := by
  obtain ⟨hb,hw,hp,hM,hS,hd,hD,hF,hJ⟩:=h
  rw [scoreMajorant_eq]
  exact scoreMajorant_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hw hp hM hS hd hD hF hJ
theorem scalar_input_bound (j:Job) (ds:List ℕ) (s:ℕ) (h:j.DimBounds ds s):
    RawScore.rawInputBound j.b j.width j.pad j.M j.caps j.factors.length ds.length≤scalarInput s := by
  obtain ⟨hb,hw,hp,hM,hS,hd,hD,hF,hJ⟩:=h
  rw [inputMajorant_eq]
  exact inputMajorant_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hw hp hM hS hd hF hJ

def fieldLimit (s:ℕ):ℕ:=5*s+10+CompactFactor.factorsBound s s s s s+CompactBounds.degreeLen s s
def packetLimit (s:ℕ):ℕ:=12*(2*fieldLimit s+1)
private theorem flatten_bound {α:Type} (xs:List (List α)) (L:ℕ) (h:∀ x∈xs,x.length≤L):
    xs.flatten.length≤xs.length*L := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem fieldWire_bound (fields:Fin 12→List Bool) (L:ℕ) (h:∀ i,(fields i).length≤L):
    (FieldPacket.wire fields).length≤12*(2*L+1):=by
  unfold FieldPacket.wire
  have h':∀ word∈(List.ofFn fun i:Fin 12=>CoeffLoad.bitField (fields i).reverse),word.length≤2*L+1:=by
    intro word hw
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw
    rw [FieldPacket.bitField_length,List.length_reverse]
    have hi:=h i
    omega
  have he:=flatten_bound _ (2*L+1) h'
  simpa using he
set_option linter.unusedSimpArgs false in
theorem fields_bound (j:Job) (ds:List ℕ) (s:ℕ) (h:j.DimBounds ds s) (hv:j.Valid ds):
    ∀ i,(j.fields i).length≤fieldLimit s := by
  obtain ⟨hb,hw,hp,hM,hS,hd,hD,hF,hJ⟩:=h
  obtain ⟨hcap,hmon,hquery,hT,hW,hM',hnum,hden,hidx,hmag⟩:=hv
  have hFwire := CompactFactor.factorsWire_bound j.b j.width j.caps.length j.M j.factors.length j.factors.reverse
    (by simp) (fun f hf=>hM' f (List.mem_reverse.mp hf))
    (fun f hf m hm=>(hmon f (List.mem_reverse.mp hf) m hm).1.le)
  have hFb:CompactFactor.factorsBound j.b j.width j.caps.length j.M j.factors.length≤CompactFactor.factorsBound s s s s s:=by
    unfold CompactFactor.factorsBound CompactFactor.factorRecordBound CompactBounds.factorLen CompactBounds.monomialLen CompactBounds.degreeLen
    gcongr
  have hq: j.query.length=j.caps.length:=boundedDegree_length hquery
  have hQ:CompactBounds.degreeLen j.b j.caps.length≤CompactBounds.degreeLen s s:=by
    unfold CompactBounds.degreeLen;gcongr
  change (2*j.b+2)*j.caps.length+1≤CompactBounds.degreeLen s s at hQ
  have hv':j.accWidth≤2*s:=by unfold Job.accWidth;omega
  intro i
  fin_cases i
  · change (OdometerInit.capsWire j.caps).length≤fieldLimit s
    rw [OdometerFromCaps.capsWire_length]
    unfold fieldLimit;omega
  · change 1≤fieldLimit s
    unfold fieldLimit;omega
  · change (bits j.b 0).length≤fieldLimit s
    rw [bits_length];unfold fieldLimit;omega
  · change 1≤fieldLimit s
    unfold fieldLimit;omega
  · change (CompactFactor.factorsWire j.b j.width j.factors.reverse).length≤fieldLimit s
    have h:=hFwire.trans hFb
    unfold fieldLimit;omega
  · change 2≤fieldLimit s
    unfold fieldLimit;omega
  · change (AddressPair.degreeSingle j.b j.query).length≤fieldLimit s
    rw [AddressPair.degreeSingle_length,hq]
    unfold fieldLimit;omega
  · change 1≤fieldLimit s
    unfold fieldLimit;omega
  · change (List.replicate j.width false).length≤fieldLimit s
    rw [List.length_replicate];unfold fieldLimit;omega
  · change (List.replicate j.pad false).length≤fieldLimit s
    rw [List.length_replicate];unfold fieldLimit;omega
  · change (bits j.accWidth j.numerator).reverse.length≤fieldLimit s
    rw [List.length_reverse,bits_length];unfold fieldLimit;omega
  · change (List.replicate j.index false).length≤fieldLimit s
    rw [List.length_replicate];unfold fieldLimit;omega
theorem packet_bound (j:Job) (ds:List ℕ) (s:ℕ) (h:j.DimBounds ds s) (hv:j.Valid ds):
    (FieldPacket.wire j.fields).length≤packetLimit s :=
  fieldWire_bound j.fields (fieldLimit s) (fields_bound j ds s h hv)
def scalarJobPrice (s:ℕ):ℕ:=
  2+packetLimit s+1+1+scalarScore s+10*(scalarInput s+4*scalarScore s+1)+4*s+3
theorem uniform_job_price (j:Job) (ds:List ℕ) (s:ℕ) (h:j.DimBounds ds s) (hv:j.Valid ds):
    j.price ds≤scalarJobPrice s := by
  have hS:=scalar_score_bound j ds s h
  have hI:=scalar_input_bound j ds s h
  have hP:=packet_bound j ds s h hv
  have hw:j.accWidth≤2*s:=by
    have hw:=h.2.1
    have hp:=h.2.2.1
    unfold Job.accWidth;omega
  unfold Job.price Job.storageBound scalarJobPrice
  omega
theorem uniform_price (ds:List ℕ) (js:List Job) (s:ℕ) (h:∀ j∈js,j.DimBounds ds s ∧ j.Valid ds):
    price ds js≤js.length*scalarJobPrice s+2 := by
  unfold price
  have he:(js.map (fun j=>j.price ds)).sum≤js.length*scalarJobPrice s:=by
    induction js with
    | nil=>simp
    | cons j js ih=>
      have hj:=h j (by simp)
      have h₁:=uniform_job_price j ds s hj.1 hj.2
      have h₂:=ih (fun j hj=>h j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  omega
theorem uniform_input_length (v:ℕ) (ds:List ℕ) (js:List Job) (s:ℕ) (h:∀ j∈js,j.DimBounds ds s ∧ j.Valid ds):
    inputLength v ds js≤v+(ds.length*(2*v+2)+1)+js.length*(packetLimit s+2)+1 := by
  have hh:(js.flatMap Job.wire).length≤js.length*(packetLimit s+2):=by
    induction js with
    | nil=>simp
    | cons j js ih=>
      have hj:=h j (by simp)
      have hP:=packet_bound j ds s hj.1 hj.2
      have h₂:=ih (fun j hj=>h j (by simp [hj]))
      simp only [List.flatMap_cons,List.length_append,Job.wire,List.length_cons,Nat.add_mul,one_mul]
      omega
  unfold inputLength
  rw [MultiplierProduct.wire_length]
  omega
def uniformClock (v J K s:ℕ):ℕ:=
  let T:=K*scalarJobPrice s+2
  let L:=v+(J*(2*v+2)+1)+K*(packetLimit s+2)+1
  T*(1+4*(2*(L+T*4)+3))
theorem uniform_clock (v:ℕ) (ds:List ℕ) (js:List Job) (s:ℕ) (h:∀ j∈js,j.DimBounds ds s ∧ j.Valid ds):
    clock v ds js≤uniformClock v ds.length js.length s := by
  have hT:=uniform_price ds js s h
  have hL:=uniform_input_length v ds js s h
  unfold clock uniformClock
  exact Nat.mul_le_mul hT (by omega)

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
