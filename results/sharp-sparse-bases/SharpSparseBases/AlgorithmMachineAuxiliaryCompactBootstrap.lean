module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactLength
public import SharpSparseBases.AlgorithmMachineCompactIngressMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm CompactWidthHorner
open scoped Polynomial
noncomputable section
noncomputable def bootPoly (d:ℕ):Polynomial ℕ:=
  Polynomial.C (2*(d+2)+4)*Polynomial.X+Polynomial.C (d+2+3)
abbrev bootL (d:ℕ):ℕ:=(bootPoly d).natDegree+1
def bootW (d S:ℕ):ℕ:=(2*(d+2)+4)*S+(d+2)+3
theorem bootPoly_eval (d S:ℕ):(bootPoly d).eval S=bootW d S:=by simp [bootPoly,bootW,Nat.add_assoc]
def sourceWire {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):List Bool:=
  CompactPad.sourceInput (RawPadding.rawValues N C sizes) qs
theorem sourceWire_length {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    (sourceWire N C sizes qs).length=RawPadding.compactSize N C sizes qs:=by
  simp [sourceWire,CompactPad.sourceInput,CompactPad.compactStream,CompactPad.headerWire,CompactPad.sourceHeader,RawPadding.compactSize,Function.comp_def];rfl
theorem compact_fields_fit {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (w:ℕ)
    (hw:(sourceWire N C sizes qs).length≤w):
    (∀i,(RawPadding.compactWord (RawPadding.rawValues N C sizes i)).length≤w) ∧
    (∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):=by
  constructor
  · intro i
    have H:=CompactIngress.header_field_bound (RawPadding.compactHeader N C sizes) i
    exact H.trans (by rw [sourceWire_length] at hw;unfold RawPadding.compactSize at hw;omega)
  · intro r hr c hc x hx
    have hr':r.map (List.map RawPadding.compactWord)∈RawPadding.compactRequests qs:=List.mem_map.mpr ⟨r,hr,rfl⟩
    have hc':c.map RawPadding.compactWord∈r.map (List.map RawPadding.compactWord):=List.mem_map.mpr ⟨c,hc,rfl⟩
    have hx':RawPadding.compactWord x∈c.map RawPadding.compactWord:=List.mem_map.mpr ⟨x,hx,rfl⟩
    have H:=CompactIngress.source_field_bound _ _ hr' _ hc' _ hx'
    exact H.trans (by rw [sourceWire_length] at hw;unfold RawPadding.compactSize at hw;omega)
theorem eval_size_preserved {L:ℕ} (i:ℕ) (v:Fin (2*L+2)→ℕ):
    UnaryHornerCircuit.evalFrom gates i v (sizeKey L)=v (sizeKey L):=by
  by_cases hi:i<L
  · rw [UnaryHornerCircuit.evalFrom,dite_eq_left hi,eval_size_preserved (i+1)]
    unfold UnaryHornerCircuit.update
    rw [Function.update_of_ne]
    intro e
    have h:=congrArg Fin.val e
    change 0=i+1+1 at h
    omega
  · rw [UnaryHornerCircuit.evalFrom,dite_eq_right hi]
termination_by L-i
inductive BootBank (d:ℕ) | raw | saved | rev | prep (k:CompactIngressMachine.Bank (bootL d))
 | header (k:RawHeader.Bank (d+4)) | weight (k:RawWeight.Bank) | log (k:BinaryLog.Bank)
 deriving DecidableEq,Fintype
inductive BootPhase (d:ℕ) | copy (p:CopyWord.Phase)
 | prep (p:CompactIngressMachine.Phase (d+4) (bootL d))
 | header (p:RawHeader.Phase (d+4)) | weight (p:RawWeight.Phase) | log (p:BinaryLog.Phase) | done
 deriving Fintype
abbrev BootAlphabet {d:ℕ} (_:BootBank d):Type:=Bool
abbrev BootCfg d:=TM2.Cfg (@BootAlphabet d) (BootPhase d) (Option Bool)
abbrev BootStmt d:=TM2.Stmt (@BootAlphabet d) (BootPhase d) (Option Bool)
def copySlot {d:ℕ}:CopyWord.Bank→BootBank d
 | .source=>.raw | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.prep (.compute .raw)
def copyLayout (d:ℕ):Layout CopyWord.Alphabet (@BootAlphabet d):=
 ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def prepLayout (d:ℕ):Layout (@CompactIngressMachine.Alphabet (bootL d)) (@BootAlphabet d):=
 ⟨⟨BootBank.prep,fun _ _ e=>BootBank.prep.inj e⟩,fun _=>Equiv.refl Bool⟩
def headerSlot {d:ℕ}:RawHeader.Bank (d+4)→BootBank d
 | .stream=>.prep (.pad .out) | k=>.header k
def headerLayout (d:ℕ):Layout (RawHeader.Alphabet (d+4)) (@BootAlphabet d):=
 ⟨⟨headerSlot,by intro a b e;cases a <;> cases b <;> simp_all [headerSlot]⟩,fun _=>Equiv.refl Bool⟩
def weightSlot {d:ℕ}:RawWeight.Bank→BootBank d
 | .raw b=>.header (.field (if b then RawGuard.mKey (d+2) else RawGuard.nKey (d+2)))
 | k=>.weight k
def weightBack {d:ℕ}:BootBank d→RawWeight.Bank
 | .header (.field i)=>if i=RawGuard.mKey (d+2) then .raw true else .raw false
 | .weight k=>k
 | _=>.saved
theorem weight_left (d:ℕ):Function.LeftInverse (@weightBack d) (@weightSlot d):=by
  intro k;cases k with
  | raw b=>cases b <;> simp [weightBack,weightSlot,RawGuard.nKey_ne_mKey]
  | _=>rfl
def weightLayout (d:ℕ):Layout RawWeight.Alphabet (@BootAlphabet d):=
 ⟨⟨weightSlot,(weight_left d).injective⟩,fun _=>Equiv.refl Bool⟩
def logSlot {d:ℕ}:BinaryLog.Bank→BootBank d
 | .input=>.weight (.aux .word) | k=>.log k
def logLayout (d:ℕ):Layout BinaryLog.Alphabet (@BootAlphabet d):=
 ⟨⟨logSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def bootMachine (d:ℕ):BootPhase d→BootStmt d
 | .copy p=>relocate (copyLayout d) BootPhase.copy (fun _=>.prep (.compute (.count .scan))) (CopyWord.machine p)
 | .prep p=>relocate (prepLayout d) BootPhase.prep (fun _=>.header (RawHeader.phaseAt (d+4) 0)) (CompactIngressMachine.machine (bootPoly d) p)
 | .header p=>relocate (headerLayout d) BootPhase.header (fun _=>.weight (.copy false (.read false))) (RawHeader.machine p)
 | .weight p=>relocate (weightLayout d) BootPhase.weight (fun _=>.log .reverse) (RawWeight.machine (d+2) p)
 | .log p=>relocate (logLayout d) BootPhase.log (fun _=>.done) (BinaryLog.machine p)
 | .done=>.halt
def bootInput (d:ℕ) (raw:List Bool):BootCfg d:=
  ⟨some (.copy (.read false)),none,fun | .raw=>raw | _=>[]⟩
def sizeOwner (d:ℕ):BootBank d:=.prep (.compute (.calc (.source (sizeKey (bootL d)))))
def logOwner (d:ℕ):BootBank d:=.log .count

theorem boot_fit {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    let w:=bootW d (sourceWire N C sizes qs).length
    0<w ∧ N<2^w ∧ C<2^w ∧ Nat.log 2 N<2^w ∧
      2*AuxiliaryWeightMachine.num (d+2) N<2^w ∧ AuxiliaryWeightMachine.den (d+2) C<2^w:=by
  intro w
  obtain ⟨hw,hN,hC,_,hl,ha,hb⟩:=RawWidth.width_fit (d+2) N C (by omega)
  have h:=RawPadding.shared_width_compact N C sizes qs
  have hW:RawWidth.width (d+2) N C≤w:=by
    dsimp [w,bootW]
    rw [sourceWire_length]
    have hM:=Nat.mul_le_mul_right (RawPadding.compactSize N C sizes qs) (show 2*(d+2)+3≤2*(d+2)+4 by omega)
    omega
  have H:(2:ℕ)^(RawWidth.width (d+2) N C)≤2^w:=Nat.pow_le_pow_right (by decide) hW
  exact ⟨hw.trans_le hW,hN.trans_le H,hC.trans_le H,hl.trans_le H,ha.trans_le H,hb.trans_le H⟩
def bootClock (d S:ℕ):ℕ:=3*S+4+CompactIngressMachine.clock (bootPoly d) S+
  (d+4)*(4*bootW d S+4)+1+RawWeight.price (bootW d S) (d+2)+3*bootW d S+4+1
theorem bootClock_poly (d:ℕ):CompactIngressClock.BoundedPoly (bootClock d):=by
  open CompactIngressClock in
  unfold bootClock RawWeight.price AuxiliaryWeightBinary.price AuxiliaryWeightMachine.polyClock FixedPower.clock FixedPower.roundClock RatioLog.hitClock bootW
  repeat' first | apply add_poly | apply mul_poly | exact const_poly _ | exact id_poly | exact width_price_poly _ | exact padded_width_poly _
theorem boot_stage {d:ℕ} {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) (@BootAlphabet d)) (tag:Λ→BootPhase d) (next:BootPhase d)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ (Option Bool))
    (hcode:∀ q,bootMachine d (tag q)=relocate L tag (fun _=>next) (child q))
    (hsym:∀ k,L.symbols k=Equiv.refl Bool)
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ (Option Bool)} {s:K→List Bool}
    {b:BootCfg d}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b):
    ∃ z,Ticks (TM2.step (bootMachine d)) n b ⟨some next,none,z⟩ ∧
      (∀ k,z (L.slot k)=s k) ∧ (∀ j,(∀ k,j≠L.slot k)→z j=b.stk j):=by
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next L tag (fun _=>next) child (bootMachine d) hcode h hb
  refine ⟨z,hz,?_,hf⟩
  intro k
  have H:=congrFun hp k
  unfold project at H
  simpa [hsym] using H
theorem boot_copy (d:ℕ) (raw:List Bool):
    ∃ s,Ticks (TM2.step (bootMachine d)) (3*raw.length+4) (bootInput d raw)
      ⟨some (.prep (.compute (.count .scan))),none,s⟩ ∧
      s .raw=raw ∧ (∀ k,s (.prep k)=(CompactIngressMachine.initial (d+4) (bootL d) raw).stk k) ∧
      (∀ k,s (.header k)=[]) ∧ (∀ k,s (.weight k)=[]) ∧ (∀ k,s (.log k)=[]):=by
  have h:=CopyWord.encoded_forward_copy raw none
  obtain ⟨s,hS,hs,hf⟩:=boot_stage (copyLayout d) BootPhase.copy (.prep (.compute (.count .scan))) CopyWord.machine
    (fun _=>rfl) (fun _=>rfl) h (b:=bootInput d raw) (by
      refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,bootInput,CopyWord.cfg,CopyWord.owners])
  refine ⟨s,hS,hs .source,?_,?_,?_,?_⟩
  · intro k;cases k with
    | compute j=>cases j with
      | raw=>exact hs .forwardCopy
      | _=>exact hf _ (by intro a;cases a <;> simp [copyLayout,copySlot])
    | pad j=>exact hf _ (by intro a;cases a <;> simp [copyLayout,copySlot])
  · intro k;exact hf _ (by intro a;cases a <;> simp [copyLayout,copySlot])
  · intro k;exact hf _ (by intro a;cases a <;> simp [copyLayout,copySlot])
  · intro k;exact hf _ (by intro a;cases a <;> simp [copyLayout,copySlot])
theorem boot_encoded {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (hN:2≤N) (hC:0<C):
    let raw:=sourceWire N C sizes qs
    ∃ n≤bootClock d raw.length,∃ z,Ticks (TM2.step (bootMachine d)) n (bootInput d raw) ⟨none,none,z⟩ ∧
      z .raw=raw ∧ z (sizeOwner d)=List.replicate raw.length false ∧
      z (logOwner d)=List.replicate (Nat.log 2 (auxiliaryWeight (d+2) N C)) false:=by
  intro raw
  let w:=bootW d raw.length
  let fields:Fin (d+4)→List Bool:=fun i=>bits w (RawPadding.rawValues N C sizes i)
  let tail:=SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)
  let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed (bootPoly d) (bootL d) raw.length)
  have hw:raw.length≤w:=by
    dsimp [w,bootW]
    have H:=Nat.mul_le_mul_right raw.length (show 1≤2*(d+2)+4 by omega)
    simp only [Nat.one_mul] at H
    omega
  obtain ⟨hff,hfq⟩:=compact_fields_fit N C sizes qs w hw
  have hew:(bootPoly d).eval raw.length=w:=bootPoly_eval _ _
  obtain ⟨a,hA,h1⟩:=CompactIngressMachine.encoded (bootPoly d) (RawPadding.rawValues N C sizes) qs
    (by rw [←show raw=CompactPad.sourceInput (RawPadding.rawValues N C sizes) qs from rfl,hew];exact hff)
    (by rw [←show raw=CompactPad.sourceInput (RawPadding.rawValues N C sizes) qs from rfl,hew];exact hfq)
  change a≤CompactIngressMachine.clock (bootPoly d) raw.length at hA
  change Ticks (TM2.step (CompactIngressMachine.machine (bootPoly d))) a
    (CompactIngressMachine.initial (d+4) (bootL d) raw)
    (CompactIngressMachine.output none (CompactPad.paddedInput ((bootPoly d).eval raw.length) (RawPadding.rawValues N C sizes) qs) v) at h1
  rw [hew] at h1
  obtain ⟨s,h0,hsraw,hprep,hsheader,hsweight,hslog⟩:=boot_copy d raw
  obtain ⟨u,h2,hu,huf⟩:=boot_stage (prepLayout d) BootPhase.prep (.header (RawHeader.phaseAt (d+4) 0))
    (CompactIngressMachine.machine (bootPoly d)) (fun _=>rfl) (fun _=>rfl) h1
    (b:=⟨some (.prep (.compute (.count .scan))),none,s⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change (s (.prep k)).map id=_;rw [List.map_id];exact hprep k)
  have huraw:u .raw=raw:=(huf _ (by intro k;cases k <;> simp [prepLayout])).trans hsraw
  have husize:u (sizeOwner d)=List.replicate raw.length false:=by
    have H:=hu (.compute (.calc (.source (sizeKey (bootL d)))))
    change u (sizeOwner d)=List.replicate (v (sizeKey (bootL d))) false at H
    rw [show v (sizeKey (bootL d))=raw.length by exact (eval_size_preserved 0 _).trans (seed_size _ _ _)] at H
    exact H
  have hstream:u (.prep (.pad .out))=RawHeader.wireFrom fields 0++tail:=hu (.pad .out)
  have huheader (k:RawHeader.Bank (d+4)):u (.header k)=[]:=(huf _ (by intro j;cases j <;> simp [prepLayout])).trans (hsheader k)
  have huweight (k:RawWeight.Bank):u (.weight k)=[]:=(huf _ (by intro j;cases j <;> simp [prepLayout])).trans (hsweight k)
  have hulog (k:BinaryLog.Bank):u (.log k)=[]:=(huf _ (by intro j;cases j <;> simp [prepLayout])).trans (hslog k)
  have h3:=RawHeader.encoded_header fields tail
  obtain ⟨b,h4,hb,hbf⟩:=boot_stage (headerLayout d) BootPhase.header (.weight (.copy false (.read false)))
    RawHeader.machine (fun _=>rfl) (fun _=>rfl) h3
    (b:=⟨some (.header (RawHeader.phaseAt (d+4) 0)),none,u⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext k
      change (u (headerSlot k)).map id=_
      rw [List.map_id]
      cases k <;> first | exact hstream | exact huheader _)
  have hbn:b (.header (.field (RawGuard.nKey (d+2))))=bits w N:=hb (.field (RawGuard.nKey (d+2)))
  have hbc:b (.header (.field (RawGuard.mKey (d+2))))=bits w C:=hb (.field (RawGuard.mKey (d+2)))
  have hbweight (k:RawWeight.Bank):b (.weight k)=[]:=(hbf _ (by intro j;cases j <;> simp [headerLayout,headerSlot])).trans (huweight k)
  have hblog (k:BinaryLog.Bank):b (.log k)=[]:=(hbf _ (by intro j;cases j <;> simp [headerLayout,headerSlot])).trans (hulog k)
  obtain ⟨hwpos,hNfit,hCfit,hl,ha,hden⟩:=boot_fit N C sizes qs
  obtain ⟨t,ht,z,h5,hzN,hzC,hzW⟩:=RawWeight.encoded (d+2) w N C hwpos hN hNfit hl hC hCfit ha hden
  obtain ⟨c,h6,hc,hcf⟩:=boot_stage (weightLayout d) BootPhase.weight (.log .reverse)
    (RawWeight.machine (d+2)) (fun _=>rfl) (fun _=>rfl) h5
    (b:=⟨some (.weight (.copy false (.read false))),none,b⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext k
      change (b (weightSlot k)).map id=_
      rw [List.map_id]
      cases k with
      | raw flag=>cases flag <;> first | exact hbn | exact hbc
      | _=>exact hbweight _)
  have hcW:c (.weight (.aux .word))=bits w (auxiliaryWeight (d+2) N C):=(hc (.aux .word)).trans hzW
  have hclog (k:BinaryLog.Bank):c (.log k)=[]:=(hcf _ (by intro j;cases j <;> simp [weightLayout,weightSlot])).trans (hblog k)
  have hnum:2*AuxiliaryWeightMachine.num (d+2) N<2^w:=ha
  have hWfit:auxiliaryWeight (d+2) N C<2^w:=
    (AuxiliaryWeightBinary.weight_le_width w (d+2) N C hwpos (by omega)).trans_lt Nat.lt_two_pow_self
  have h7:=BinaryLog.encoded_log w (auxiliaryWeight (d+2) N C) hWfit
  obtain ⟨e,h8,he,hef⟩:=boot_stage (logLayout d) BootPhase.log .done BinaryLog.machine (fun _=>rfl) (fun _=>rfl) h7
    (b:=⟨some (.log .reverse),none,c⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext k
      change (c (logSlot k)).map id=_
      rw [List.map_id]
      cases k <;> first | exact hcW | exact hclog _)
  have heraw:e .raw=raw:= (hef _ (by intro k;cases k <;> simp [logLayout,logSlot])).trans
    ((hcf _ (by intro k;cases k <;> simp [weightLayout,weightSlot])).trans
      ((hbf _ (by intro k;cases k <;> simp [headerLayout,headerSlot])).trans huraw))
  have hesize:e (sizeOwner d)=List.replicate raw.length false:=
    (hef _ (by intro k;cases k <;> simp [sizeOwner,logLayout,logSlot])).trans
      ((hcf _ (by intro k;cases k <;> simp [sizeOwner,weightLayout,weightSlot])).trans
        ((hbf _ (by intro k;cases k <;> simp [sizeOwner,headerLayout,headerSlot])).trans husize))
  have helog:e (logOwner d)=List.replicate (Nat.log 2 (auxiliaryWeight (d+2) N C)) false:=he .count
  have h9:TM2.step (bootMachine d) ⟨some .done,none,e⟩=some ⟨none,none,e⟩:=rfl
  refine ⟨_,?_,e,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h0 h2) h4) h6) h8) (ticks_one h9),heraw,hesize,helog⟩
  have hhead:RawHeader.costFrom fields 0≤(d+4)*(4*w+4):=by
    unfold RawHeader.costFrom RawHeader.pending fields
    simp [List.map_ofFn,bits_length,Function.comp_def]
    ring_nf; rfl
  change t≤RawWeight.price w (d+2) at ht
  unfold bootClock
  change 3*raw.length+4+a+(RawHeader.costFrom fields 0+1)+t+(3*w+4)+1≤3*raw.length+4+CompactIngressMachine.clock (bootPoly d) raw.length+(d+4)*(4*w+4)+1+RawWeight.price w (d+2)+3*w+4+1
  omega
end
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
