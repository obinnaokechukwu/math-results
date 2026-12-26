module
public import SharpSparseBases.AlgorithmMachineCoordinateEmit
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineWeightedMonoEmit
public import SharpSparseBases.AlgorithmMachineCompactEntry

/-! Literal 0/1 exponent and weight monomial construction. Actual
boolean exponent flags are read from a finite word in reverse order.
Width templates are physically copied, low bits set, real marked
coordinates and compact coefficient record emitted. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TinyMono
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | flags | expTemplate | coeffTemplate | copyWork | word | degree | coordWork | recordWork | out
deriving DecidableEq, Repr, Fintype
inductive Mode | exp (x c : Bool) | coeff (c : Bool) deriving DecidableEq, Repr, Fintype
inductive Phase | init (c : Bool) | next (c : Bool) | copy (m : Mode) (p : CompactCopy.Phase)
  | set (m : Mode) | coord (c : Bool) (p : CoordinateEmit.Phase) | record (p : WeightedMonoEmit.Phase) | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def copySlot (m : Mode) : CompactCopy.Bank→Bank
  | .source=>match m with | .exp _ _=>.expTemplate | .coeff _=>.coeffTemplate
  | .work=>.copyWork | .out=>.word
def copyLayout (m : Mode) : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨copySlot m,by intro k l h;cases m <;> cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coordSlot : CoordinateEmit.Bank→Bank | .word=>.word | .rev=>.coordWork | .degree=>.degree
def coordLayout : Layout CoordinateEmit.Alphabet Alphabet :=
  ⟨⟨coordSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def recordSlot : WeightedMonoEmit.Bank→Bank | .degree=>.degree | .coeff=>.word | .work=>.recordWork | .out=>.out
def recordLayout : Layout WeightedMonoEmit.Alphabet Alphabet :=
  ⟨⟨recordSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def modeBit : Mode→Bool | .exp x _=>x | .coeff c=>c
def afterSet : Mode→Phase | .exp _ c=>.coord c .start | .coeff _=>.record .reverse

def machine : Phase→Stmt
  | .init c=>.push .degree (fun _=>false) (.goto fun _=>.next c)
  | .next c=>.pop .flags (fun _ x=>x) (.goto fun
    | some x=>.copy (.exp x c) .take | none=>.copy (.coeff c) .take)
  | .copy m p=>relocate (copyLayout m) (Phase.copy m) (fun _=>.set m) (CompactCopy.machine p)
  | .set m=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .word (fun _=>modeBit m) (.goto fun _=>afterSet m)) (.goto fun _=>.error))
  | .coord c p=>relocate coordLayout (Phase.coord c) (fun _=>.next c) (CoordinateEmit.machine p)
  | .record p=>relocate recordLayout Phase.record (fun _=>.done) (WeightedMonoEmit.machine p)
  | .done | .error=>.halt

def owners (flags expTemplate coeffTemplate word degree out : List Bool) : Bank→List Bool
  | .flags=>flags | .expTemplate=>expTemplate | .coeffTemplate=>coeffTemplate | .word=>word
  | .degree=>degree | .out=>out | _=>[]
def cfg (p : Phase) (r : Reg) (flags expTemplate coeffTemplate word degree out : List Bool) : Cfg :=
  ⟨some p,r,owners flags expTemplate coeffTemplate word degree out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | copy m p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | coord c p=>rw [machine,relocate_calls];exact CoordinateEmit.stack_calls p
  | record p=>rw [machine,relocate_calls];exact WeightedMonoEmit.stack_calls p
  | init c | next c | set m | done | error=>decide +revert

private theorem copyGet (m : Mode) {s : Bank→List Bool} {t : CompactCopy.Bank→List Bool}
    (h : project (copyLayout m) s=t) (k : CompactCopy.Bank) : s (copySlot m k)=t k := by
  have hh:=congrFun h k;change (s (copySlot m k)).map id=t k at hh;simpa using hh
private theorem coordGet {s : Bank→List Bool} {t : CoordinateEmit.Bank→List Bool}
    (h : project coordLayout s=t) (k : CoordinateEmit.Bank) : s (coordSlot k)=t k := by
  have hh:=congrFun h k;change (s (coordSlot k)).map id=t k at hh;simpa using hh
private theorem recordGet {s : Bank→List Bool} {t : WeightedMonoEmit.Bank→List Bool}
    (h : project recordLayout s=t) (k : WeightedMonoEmit.Bank) : s (recordSlot k)=t k := by
  have hh:=congrFun h k;change (s (recordSlot k)).map id=t k at hh;simpa using hh

theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [bits,ih,List.replicate_succ]
theorem bits_bool (w : ℕ) (x : Bool) :
    bits (w+1) x.toNat=x::bits w 0 := by
  cases x <;> simp [bits]

set_option linter.unusedSimpArgs false in
private theorem nextStep (x c : Bool) (flags et ct degree out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.next c) r (x::flags) et ct [] degree out)=
      some (cfg (.copy (.exp x c) .take) (some x) flags et ct [] degree out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem setStep (m : Mode) (flags et ct word degree out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.set m) r flags et ct (false::word) degree out)=
      some (cfg (afterSet m) (some false) flags et ct (modeBit m::word) degree out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

theorem one_coord (b w : ℕ) (x c : Bool) (flags degree out : List Bool) (r : Reg) (hb : 0<b) :
    Ticks (TM2.step machine) (5*b+11)
      (cfg (.next c) r (x::flags) (bits b 0) (bits w 0) [] degree out)
      (cfg (.next c) none flags (bits b 0) (bits w 0) [] (true::CoeffLoad.bitField (bits b x.toNat)++degree) out) := by
  let et:=bits b 0
  let ct:=bits w 0
  have h₁:=ticks_one (nextStep x c flags et ct degree out r)
  have hc:=CompactCopy.encoded_copy et [] (some x)
  have hr : Related (copyLayout (.exp x c)) (Phase.copy (.exp x c)) (fun _=>.set (.exp x c))
      (CompactCopy.cfg .take (some x) et [] []) (cfg (.copy (.exp x c) .take) (some x) flags et ct [] degree out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners flags et ct [] degree out) (copySlot (.exp x c) k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (copyLayout (.exp x c)) (Phase.copy (.exp x c)) (fun _=>.set (.exp x c))
    CompactCopy.machine machine (fun _=>rfl) hc hr
  have he : s=owners flags et ct et degree out := by
    funext k
    cases k with
    | expTemplate=>exact copyGet (.exp x c) hsv .source
    | copyWork=>exact copyGet (.exp x c) hsv .work
    | word=>
      change s .word=et
      have hh:=copyGet (.exp x c) hsv .out
      change s .word=et++[] at hh;simpa using hh
    | flags | coeffTemplate | degree | coordWork | recordWork | out=>apply hsf;intro j;cases j <;> intro he <;> cases he
  subst s
  have hb' : b=b-1+1:=by omega
  have hset : TM2.step machine (cfg (.set (.exp x c)) none flags et ct et degree out)=
      some (cfg (.coord c .start) (some false) flags et ct (bits b x.toNat) degree out) := by
    have hh:=setStep (.exp x c) flags et ct (bits (b-1) 0) degree out none
    have hB : et=false::bits (b-1) 0 := by dsimp [et];rw [hb'] ;exact bits_bool _ false
    have hX : bits b x.toNat=x::bits (b-1) 0 := by rw [hb'];exact bits_bool _ x
    simp only [modeBit,afterSet] at hh
    rw [←hB,←hX] at hh
    exact hh
  have hC:=CoordinateEmit.encoded_coordinate (bits b x.toNat) degree (some false)
  have hr' : Related coordLayout (Phase.coord c) (fun _=>.next c)
      (CoordinateEmit.cfg .start (some false) (bits b x.toNat) [] degree)
      (cfg (.coord c .start) (some false) flags et ct (bits b x.toNat) degree out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners flags et ct (bits b x.toNat) degree out) (coordSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next coordLayout (Phase.coord c) (fun _=>.next c)
    CoordinateEmit.machine machine (fun _=>rfl) hC hr'
  have he' : t=owners flags et ct [] (true::CoeffLoad.bitField (bits b x.toNat)++degree) out := by
    funext k
    cases k with
    | word=>exact coordGet htv .word
    | coordWork=>exact coordGet htv .rev
    | degree=>exact coordGet htv .degree
    | flags | expTemplate | coeffTemplate | copyWork | recordWork | out=>apply htf;intro j;cases j <;> decide
  subst t
  have hfin:=ticks_join (ticks_join (ticks_join h₁ hs) (ticks_one hset)) ht
  simp only [et,bits_length] at hfin
  have htime : 1+(2*b+3)+1+(3*b+6)=5*b+11 := by omega
  rw [htime] at hfin
  exact hfin

def emitDegree (b : ℕ) : List Bool→List Bool→List Bool
  | [],degree=>degree
  | x::xs,degree=>emitDegree b xs (true::CoeffLoad.bitField (bits b x.toNat)++degree)

theorem coordinate_loop (b w : ℕ) (c : Bool) (flags degree out : List Bool) (r : Reg) (hb : 0<b) :
    ∃ z,Ticks (TM2.step machine) (flags.length*(5*b+11)) (cfg (.next c) r flags (bits b 0) (bits w 0) [] degree out)
      (cfg (.next c) z [] (bits b 0) (bits w 0) [] (emitDegree b flags degree) out) := by
  induction flags generalizing degree r with
  | nil=>exact ⟨r,by simp [emitDegree];exact .nil _⟩
  | cons x xs ih=>
    have ht:=one_coord b w x c xs degree out r hb
    obtain ⟨z,hz⟩:=ih (true::CoeffLoad.bitField (bits b x.toNat)++degree) none
    refine ⟨z,?_⟩
    simpa [emitDegree,Nat.add_mul,Nat.one_mul,Nat.add_comm] using ticks_join ht hz

theorem emitDegree_exact (b : ℕ) (flags degree : List Bool) :
    emitDegree b flags degree=(flags.reverse.map Bool.toNat).flatMap (fun n=>true::CoeffLoad.bitField (bits b n))++degree := by
  induction flags generalizing degree with
  | nil=>rfl
  | cons x xs ih=>simp [emitDegree,ih,List.reverse_cons,List.map_append,List.flatMap_append,List.append_assoc]

def prefixInput (b w : ℕ) (flags : List Bool) (c : Bool) (out : List Bool) : Cfg :=
  cfg (.init c) none flags.reverse (bits b 0) (bits w 0) [] [] out

def prefixOutput (b w : ℕ) (flags : List Bool) (c : Bool) (out : List Bool) : Cfg :=
  ⟨none,none,owners [] (bits b 0) (bits w 0) [] [] ((CompactEntry.monomialWire b w (flags.map Bool.toNat,c.toNat)).reverse++out)⟩

def monoPrice (b w : ℕ) (flags : List Bool) : ℕ :=
  flags.length*(5*b+11)+3*w+2*((2*b+2)*flags.length+1)+12

theorem encoded_tiny_mono (b w : ℕ) (flags : List Bool) (c : Bool) (out : List Bool) (hb : 0<b) (hw : 0<w) :
    Ticks (TM2.step machine) (monoPrice b w flags) (prefixInput b w flags c out) (prefixOutput b w flags c out) := by
  let et:=bits b 0
  let ct:=bits w 0
  let degree:=AddressPair.degreeSingle b (flags.map Bool.toNat)
  have h₁ : TM2.step machine (prefixInput b w flags c out)=
      some (cfg (.next c) none flags.reverse et ct [] [false] out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,prefixInput]
    funext k;cases k <;> rfl
  obtain ⟨r,h₂⟩:=coordinate_loop b w c flags.reverse [false] out none hb
  rw [emitDegree_exact,List.reverse_reverse] at h₂
  change Ticks (TM2.step machine) (flags.reverse.length*(5*b+11))
    (cfg (.next c) none flags.reverse et ct [] [false] out)
    (cfg (.next c) r [] et ct [] degree out) at h₂
  have h₃ : TM2.step machine (cfg (.next c) r [] et ct [] degree out)=
      some (cfg (.copy (.coeff c) .take) none [] et ct [] degree out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  have hc:=CompactCopy.encoded_copy ct [] none
  have hr : Related (copyLayout (.coeff c)) (Phase.copy (.coeff c)) (fun _=>.set (.coeff c))
      (CompactCopy.cfg .take none ct [] []) (cfg (.copy (.coeff c) .take) none [] et ct [] degree out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners [] et ct [] degree out) (copySlot (.coeff c) k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (copyLayout (.coeff c)) (Phase.copy (.coeff c)) (fun _=>.set (.coeff c))
    CompactCopy.machine machine (fun _=>rfl) hc hr
  have he : s=owners [] et ct ct degree out := by
    funext k
    cases k with
    | coeffTemplate=>exact copyGet (.coeff c) hsv .source
    | copyWork=>exact copyGet (.coeff c) hsv .work
    | word=>
      change s .word=ct
      have hh:=copyGet (.coeff c) hsv .out
      change s .word=ct++[] at hh;simpa using hh
    | flags | expTemplate | degree | coordWork | recordWork | out=>apply hsf;intro j;cases j <;> intro he <;> cases he
  subst s
  have hw' : w=w-1+1:=by omega
  have hs' : TM2.step machine (cfg (.set (.coeff c)) none [] et ct ct degree out)=
      some (cfg (.record .reverse) (some false) [] et ct (bits w c.toNat) degree out) := by
    have hh:=setStep (.coeff c) [] et ct (bits (w-1) 0) degree out none
    have hW : ct=false::bits (w-1) 0 := by dsimp [ct];rw [hw'];exact bits_bool _ false
    have hX : bits w c.toNat=c::bits (w-1) 0 := by rw [hw'];exact bits_bool _ c
    simp only [modeBit,afterSet] at hh
    rw [←hW,←hX] at hh
    exact hh
  have hM:=WeightedMonoEmit.encoded_monomial degree (bits w c.toNat) out (some false)
  have hrel : Related recordLayout Phase.record (fun _=>.done)
      (WeightedMonoEmit.cfg .reverse (some false) degree (bits w c.toNat) [] out)
      (cfg (.record .reverse) (some false) [] et ct (bits w c.toNat) degree out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners [] et ct (bits w c.toNat) degree out) (recordSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next recordLayout Phase.record (fun _=>.done)
    WeightedMonoEmit.machine machine (fun _=>rfl) hM hrel
  have he' : t=(prefixOutput b w flags c out).stk := by
    funext k
    cases k with
    | word=>exact recordGet htv .coeff
    | degree=>exact recordGet htv .degree
    | recordWork=>exact recordGet htv .work
    | out=>exact recordGet htv .out
    | flags | expTemplate | coeffTemplate | copyWork | coordWork=>apply htf;intro j;cases j <;> decide
  subst t
  have hlast : TM2.step machine ⟨some .done,none,(prefixOutput b w flags c out).stk⟩=
      some (prefixOutput b w flags c out):=rfl
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_one h₁) h₂) (ticks_one h₃)) hs) (ticks_one hs')) ht) (ticks_one hlast)
  simp only [List.length_reverse,ct,bits_length,degree,AddressPair.degreeSingle_length,List.length_map] at hfin
  convert hfin using 1;unfold monoPrice;omega

end SharpSparseBases.Algorithm.Binary.TinyMono
