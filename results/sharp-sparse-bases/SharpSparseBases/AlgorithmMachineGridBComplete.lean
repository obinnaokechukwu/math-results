module
public import SharpSparseBases.AlgorithmMachineGridBFloorTrace
public import SharpSparseBases.AlgorithmMachineGridChooseSampleLimits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open Turing ConditionalTM2 StackLinker
theorem pushCount_aux (a:ℕ) (s:Bank→List Bool):
    TM2.stepAux (pushCount a (.goto fun _=>.power .initial)) (none:Reg) s=
      TM2.stepAux (.goto fun _=>.power .initial) (none:Reg)
        (Function.update s (.inl (.power FixedPower.count)) (List.replicate a false++s (.inl (.power FixedPower.count)))):=by
  induction a generalizing s with
  | zero=>simp [pushCount,Function.update_eq_self]
  | succ a ih=>
    simp only [pushCount,TM2.stepAux.eq_1]
    rw [ih]
    congr 1
    funext j;by_cases h:j=(.inl (.power FixedPower.count):Bank)
    · subst j;simp [List.replicate_succ',List.append_assoc]
    · simp [Function.update_of_ne h]
theorem prepare_power (k a w N T D q:ℕ):
    Ticks (TM2.step (machine k a)) 1
      (cfg (some .tokens) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w 1) []) (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.power .initial)) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w 1) (List.replicate a false)) (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  apply ticks_one
  simp only [TM2.step.eq_2,machine,cfg,pushCount_aux,TM2.stepAux]
  congr 2
  funext j;cases j with
  | inr j=>cases j;rfl
  | inl j=>cases j with
    | ext j=>cases j <;> rfl
    | root j=>rfl
    | div j=>rfl
    | power j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> simp [words,powFrame,GridInitCommand.owners,FixedPower.count,FixedPower.owners]
theorem power_run (k a w N T D q:ℕ) (hq:q<2^w) (h1:1<2^w) (hB:q^a<2^w):
    ∃ t≤FixedPower.clock w a,Ticks (TM2.step (machine k a)) t
      (cfg (some (.power .initial)) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w 1) (List.replicate a false)) (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some .done) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w (q^a)) []) (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  obtain ⟨t,ht,h⟩:=FixedPower.encoded_pure_power w q a hq h1 hB
  refine ⟨t,ht,?_⟩
  apply liftExact k a powerLayout Phase.power (fun _=>.done) FixedPower.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | power j=>exact False.elim (hj j rfl)
      | ext j=>cases j <;> rfl
      | _=>rfl
def price (k a w N T:ℕ):ℕ:=2*w+5+N*GridRootMachine.scanPrice k w+1+1+(w+3)+(w+1)*(6*N+4)+2+
    (2*T+5)+(T+1)*(6*N+5)+1+(2*w+5)+T*(2*w+3)+2+(2*w+5)+1+FixedPower.clock w a+1
def output (k a w N T:ℕ):Host→List Bool:=
  let D:=2*ceilRoot k N
  let q:=T/D
  words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w (q^a)) []) (UnaryFloorDiv.tok T) (bits w 0) []
theorem encoded_B (k a w N T:ℕ) (hk:0<k) (hN:0<N) (hNw:N<2^w) (h1:1<2^w)
    (hfit:N^k<2^w) (hT:T<2^w) (hB:(T/(2*ceilRoot k N))^a<2^w):
    ∃ t≤price k a w N T,Ticks (TM2.step (machine k a)) t
      (cfg (some (.root (.copy false (.copy .take)))) none (start w N T)) (cfg none none (output k a w N T)):=by
  let x:=ceilRoot k N
  let D:=2*x
  let q:=T/D
  obtain ⟨hlo,hhi,_,_⟩:=GridRootMachine.ceilRoot_spec k N hk hN
  have hD:0<D:=by unfold D x;omega
  have hDN:D≤2*N:=by unfold D x;omega
  have hqT:q≤T:=Nat.div_le_self _ _
  obtain ⟨t1,h1b,h1r⟩:=root_run k a w N T hk hN hNw h1 hfit
  have h2r:=shift_run k a w N T x
  have h3r:=reverse_run k a w N T (false::bits w x)
  simp only [List.length_cons,bits_length] at h3r
  obtain ⟨t4,h4b,h4r⟩:=decode_run k a w N T x (by unfold x;omega)
  obtain ⟨t5,h5b,h5r⟩:=copy_T k a w N T D
  obtain ⟨t6,h6b,h6r⟩:=floor_run k a w N T D hD
  obtain ⟨t7,h7b,h7r⟩:=copy_zero k a w N T D q
  have h8r:=convert_run k a w N T D q (hqT.trans_lt hT)
  obtain ⟨t9,h9b,h9r⟩:=copy_one k a w N T D q
  have h10r:=prepare_power k a w N T D q
  obtain ⟨t11,h11b,h11r⟩:=power_run k a w N T D q (hqT.trans_lt hT) h1 hB
  have h12r:Ticks (TM2.step (machine k a)) 1 (cfg (some .done) none (output k a w N T)) (cfg none none (output k a w N T)):=ticks_one rfl
  have h4b':t4≤(w+1)*(6*N+4)+2:=h4b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold x;omega)) _)
  have h6b':t6≤(T+1)*(6*N+5)+1:=h6b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have h8b:q*(2*w+3)≤T*(2*w+3):=Nat.mul_le_mul_right _ hqT
  refine ⟨t1+1+(w+3)+t4+t5+t6+t7+(q*(2*w+3)+2)+t9+1+t11+1,?_ ,?_⟩
  · unfold price;omega
  · exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1r h2r) h3r) h4r) h5r) h6r) h7r) h8r) h9r) h10r) h11r) h12r
theorem output_B (k a w N T:ℕ):output k a w N T Bword=bits w ((T/(2*ceilRoot k N))^a):=rfl
theorem output_total (k a w N T:ℕ):output k a w N T (.ext .total)=UnaryFloorDiv.tok T:=rfl
theorem output_N (k a w N T:ℕ):output k a w N T Nword=bits w N:=rfl
theorem output_zero (k a w N T:ℕ):output k a w N T (.ext .zero)=bits w 0:=rfl
theorem output_one (k a w N T:ℕ):output k a w N T oneWord=bits w 1:=rfl
end SharpSparseBases.Algorithm.Binary.GridBMachine
