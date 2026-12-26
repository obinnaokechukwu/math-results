module
public import SharpSparseBases.AlgorithmMachinePivotRowSource
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic
/-! Actual allowed pivot column mask from the dense class F. A paid
address lookup at (p,z,y) is performed for every last-axis position;
each actual bit is appended in reverse, then physically reversed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotOccupancyScan
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | lookup (b:LocalAddressLookup.Bank K) | remaining | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | next | lookup (p:LocalAddressLookup.Phase K) | append | incr | reverse | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def layout (K:ℕ):Layout (@LocalAddressLookup.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.lookup,fun _ _ h=>Bank.lookup.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} (last i:Fin K):Phase K→Stmt K
  | .next=>.pop .remaining (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.lookup (.address (.run i false .outer))) (.goto fun _=>.reverse))
  | .lookup p=>relocate (layout K) Phase.lookup (fun _=>.append) (LocalAddressLookup.machine p)
  | .append=>.pop (.lookup .out) (fun _ b=>b) (.push .rev (fun b=>b.getD false) (.goto fun _=>.incr))
  | .incr=>.push (.lookup (.addr (.digit last))) (fun _=>false) (.goto fun _=>.next)
  | .reverse=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (.goto fun _=>.reverse)) (.goto fun _=>.done))
  | .done=>.halt
def owners {K:ℕ} (rad digit:Fin K→ℕ) (data:List Bool) (remaining:ℕ) (bit rev out:List Bool):Bank K→List Bool
  | .lookup b=>LocalAddressLookup.owners false 0 rad digit data [] bit b
  | .remaining=>List.replicate remaining true | .rev=>rev | .out=>out
def cfg {K:ℕ} (q:Option (Phase K)) (v:Register) (rad digit:Fin K→ℕ) (data:List Bool) (remaining:ℕ) (bit rev out:List Bool):Cfg K:=
  ⟨q,v,owners rad digit data remaining bit rev out⟩
theorem stack_calls {K:ℕ} (last i:Fin K) (p:Phase K):stackCalls (machine last i p)≤4:=by
  cases p with
  | lookup p=>rw [machine,relocate_calls];exact LocalAddressLookup.stack_calls p
  | _=>simp [machine,stackCalls]
set_option linter.unusedSimpArgs false in
theorem nextStep {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev:List Bool) (n:ℕ) (v:Register):
    TM2.step (machine last i) (cfg (some .next) v rad digit data (n+1) [] rev [])=
      some (cfg (some (.lookup (.address (.run i false .outer)))) (some true) rad digit data n [] rev []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
-- Normalize the register before the literal address lookup.
-- Its first transition reads and replaces the register. A paid reset phase
-- is not required if the first primitive is proven register-independent.
theorem start_reg {K:ℕ} (i:Fin K) (rad digit:Fin K→ℕ) (data:List Bool):
    TM2.step LocalAddressLookup.machine (LocalAddressLookup.cfg (some (.address (.run i false .outer))) (some true) false 0 rad digit data [] [])=
      TM2.step LocalAddressLookup.machine (LocalAddressLookup.cfg (some (.address (.run i false .outer))) none false 0 rad digit data [] []):=by rfl

theorem lookupRun {K:ℕ} (last:Fin K) (hK:0<K) (rad digit:Fin K→ℕ) (data rev:List Bool) (n:ℕ) (bit:Bool)
    (h:data[LocalDense.address (List.ofFn rad) (List.ofFn digit)]?=some bit):
    let i:Fin K:=⟨0,hK⟩
    Ticks (TM2.step (machine last i)) (LocalAddressChain.priceFrom i 0 rad digit+2*LocalDense.address (List.ofFn rad) (List.ofFn digit)+11)
      (cfg (some (.lookup (.address (.run i false .outer)))) (some true) rad digit data n [] rev [])
      (cfg (some .append) none rad digit data n [bit] rev []):=by
  intro i
  have H:=LocalAddressLookup.encoded_lookup_at hK rad digit data bit h
  have hr:Ticks (TM2.step LocalAddressLookup.machine) (LocalAddressChain.priceFrom i 0 rad digit+2*LocalDense.address (List.ofFn rad) (List.ofFn digit)+11)
    (LocalAddressLookup.cfg (some (.address (.run i false .outer))) (some true) false 0 rad digit data [] [])
    (LocalAddressLookup.cfg none none (LocalAddressChain.ownerFrom i false) 0 rad digit data [] [bit]):=by
    cases H with
    | cons h1 h2=>rw [←start_reg i rad digit data] at h1;exact Ticks.cons h1 h2
  have ha:Related (layout K) Phase.lookup (fun _=>.append)
    (LocalAddressLookup.cfg (some (.address (.run i false .outer))) (some true) false 0 rad digit data [] [])
    (cfg (some (.lookup (.address (.run i false .outer)))) (some true) rad digit data n [] rev []):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (layout K) Phase.lookup (fun _=>.append) LocalAddressLookup.machine (machine last i) (fun _=>rfl) hr ha
  have he:s=owners rad digit data n [bit] rev []:=by
    funext j
    cases j with
    | lookup b=>
      have H:=congrFun hp b
      change List.map id _=_ at H
      rw [List.map_id] at H
      cases b with
      | addr b=>cases b with
        | acc c=>
          change s (.lookup (.addr (.acc c)))=LocalAddressLookup.owners (LocalAddressChain.ownerFrom i false) 0 rad digit data [] [bit] (.addr (.acc c)) at H
          rw [H]
          simp [owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens]
        | _=>exact H
      | _=>exact H
    | _=>exact hf _ (by intro j h;cases h)
  rw [he] at ht
  exact ht

set_option linter.unusedSimpArgs false in
theorem appendStep {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev:List Bool) (n:ℕ) (bit:Bool):
    TM2.step (machine last i) (cfg (some .append) none rad digit data n [bit] rev [])=
      some (cfg (some .incr) (some bit) rad digit data n [] (bit::rev) []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,LocalAddressLookup.owners,Function.update]
  funext k;cases k with
  | lookup b=>cases b <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem incrStep {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev:List Bool) (n:ℕ) (v:Register):
    TM2.step (machine last i) (cfg (some .incr) v rad digit data n [] rev [])=
      some (cfg (some .next) v rad (Function.update digit last (digit last+1)) data n [] rev []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,LocalAddressLookup.owners,LocalAddressChain.owners,Function.update,
    LocalAddressChain.tokens,List.replicate_succ]
  funext k;cases k with
  | lookup b=>cases b with
    | addr b=>
      cases b <;> simp [owners,LocalAddressLookup.owners,Function.update,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,List.replicate_succ]
      split <;> simp_all [List.replicate_succ]
    | _=>rfl
  | _=>rfl

def digitAt {K:ℕ} (last:Fin K) (base:Fin K→ℕ) (j:ℕ):Fin K→ℕ:=Function.update base last (base last+j)
def look {K:ℕ} (rad digit:Fin K→ℕ) (data:List Bool):Bool:=
  data[LocalDense.address (List.ofFn rad) (List.ofFn digit)]?.getD false

def bitsFrom {K:ℕ} (last:Fin K) (rad base:Fin K→ℕ) (data:List Bool) (j n:ℕ):List Bool:=
  (List.range' j n).map fun k=>look rad (digitAt last base k) data

set_option linter.unusedSimpArgs false in
theorem nextEnd {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev:List Bool) (v:Register):
    TM2.step (machine last i) (cfg (some .next) v rad digit data 0 [] rev [])=
      some (cfg (some .reverse) none rad digit data 0 [] rev []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,List.replicate_succ,Function.update]

theorem loopRun {K:ℕ} (last:Fin K) (hK:0<K) (rad base:Fin K→ℕ) (data rev:List Bool) (j n W:ℕ) (v:Register)
    (hex:∀k,j≤k→k<j+n→data[LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))]?.isSome)
    (hW:∀k,j≤k→k<j+n→LocalAddressChain.priceFrom ⟨0,hK⟩ 0 rad (digitAt last base k)+
      2*LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))+11≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤n*(W+3)+1,Ticks (TM2.step (machine last i)) t
      (cfg (some .next) v rad (digitAt last base j) data n [] rev [])
      (cfg (some .reverse) none rad (digitAt last base (j+n)) data 0 [] ((bitsFrom last rad base data j n).reverse++rev) []):=by
  intro i
  induction n generalizing j rev v with
  | zero=>exact ⟨1,by simp,by simpa [bitsFrom] using ticks_one (nextEnd last i rad (digitAt last base j) data rev v)⟩
  | succ n ih=>
    let digit:=digitAt last base j
    let bit:=look rad digit data
    have hq:data[LocalDense.address (List.ofFn rad) (List.ofFn digit)]?=some bit:=by
      have H:=hex j (by omega) (by omega)
      cases he:data[LocalDense.address (List.ofFn rad) (List.ofFn digit)]? with
      | none=>simp [digit,he] at H
      | some b=>simp [bit,look,he]
    have h0:=ticks_one (nextStep last i rad digit data rev n v)
    have h1:=lookupRun last hK rad digit data rev n bit hq
    have h2:=ticks_one (appendStep last i rad digit data rev n bit)
    have h3:=ticks_one (incrStep last i rad digit data (bit::rev) n (some bit))
    have he:Function.update digit last (digit last+1)=digitAt last base (j+1):=by
      funext k
      by_cases hk:k=last <;> simp [digit,digitAt,Function.update,hk,Nat.add_assoc]
    rw [he] at h3
    obtain ⟨t,ht,hh⟩:=ih (bit::rev) (j+1) (some bit) (by intro k hk hl;exact hex k (by omega) (by omega))
      (by intro k hk hl;exact hW k (by omega) (by omega))
    have hr:=ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) hh
    have hw:=hW j (by omega) (by omega)
    have hB:bitsFrom last rad base data j (n+1)=bit::bitsFrom last rad base data (j+1) n:=by simp [bitsFrom,List.range'_succ,bit,digit]
    rw [hB,List.reverse_cons,List.append_assoc]
    have hN:j+(n+1)=(j+1)+n:=by omega
    rw [hN]
    refine ⟨_,?_,hr⟩
    rw [Nat.add_mul,one_mul]
    change LocalAddressChain.priceFrom i 0 rad digit+2*LocalDense.address (List.ofFn rad) (List.ofFn digit)+11≤W at hw
    dsimp [i] at hw ⊢
    omega

set_option linter.unusedSimpArgs false in
theorem reverseStep {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev out:List Bool) (b:Bool) (v:Register):
    TM2.step (machine last i) (cfg (some .reverse) v rad digit data 0 [] (b::rev) out)=
      some (cfg (some .reverse) (some b) rad digit data 0 [] rev (b::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem reverseRun {K:ℕ} (last i:Fin K) (rad digit:Fin K→ℕ) (data rev out:List Bool) (v:Register):
    Ticks (TM2.step (machine last i)) (rev.length+2)
      (cfg (some .reverse) v rad digit data 0 [] rev out)
      (cfg none none rad digit data 0 [] [] (rev.reverse++out)):=by
  induction rev generalizing out v with
  | nil=>
    have h1:TM2.step (machine last i) (cfg (some .reverse) v rad digit data 0 [] [] out)=
      some (cfg (some .done) none rad digit data 0 [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    have h2:TM2.step (machine last i) (cfg (some .done) none rad digit data 0 [] [] out)=
      some (cfg none none rad digit data 0 [] [] out):=rfl
    simpa using ticks_join (ticks_one h1) (ticks_one h2)
  | cons b rev ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one (reverseStep last i rad digit data rev out b v)) (ih (b::out) (some b))

theorem encoded_mask {K:ℕ} (last:Fin K) (hK:0<K) (rad base:Fin K→ℕ) (data:List Bool) (n W:ℕ)
    (hex:∀k,k<n→data[LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))]?.isSome)
    (hW:∀k,k<n→LocalAddressChain.priceFrom ⟨0,hK⟩ 0 rad (digitAt last base k)+
      2*LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))+11≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤n*(W+3)+1+n+2,Ticks (TM2.step (machine last i)) t
      (cfg (some .next) none rad (digitAt last base 0) data n [] [] [])
      (cfg none none rad (digitAt last base n) data 0 [] [] (bitsFrom last rad base data 0 n)):=by
  intro i
  obtain ⟨t,ht,h1⟩:=loopRun last hK rad base data [] 0 n W none (fun k _ hk=>hex k (by simpa using hk))
    (fun k _ hk=>hW k (by simpa using hk))
  simp only [Nat.zero_add,List.append_nil] at h1
  have h2:=reverseRun last i rad (digitAt last base n) data (bitsFrom last rad base data 0 n).reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,bitsFrom,List.length_map,List.length_range'] at h2
  exact ⟨_,by omega,ticks_join h1 h2⟩

open SharpSparseBases.Algorithm WeightedGreedy
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]

def sourceBase (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R):Fin (d+2)→ℕ:=
  Function.update (PivotIntersectionScan.baseDigits b rz z) 0 p.val

omit [∀i,DecidableEq (Z i)] in
theorem query_eq (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R) (k:ℕ):
    digitAt (Fin.last (d+1)) (sourceBase b rz z p) k=
    PivotCellPair.queryDigits (0:Fin (d+2))
      (PivotIntersectionScan.advanceDigits (Fin.last (d+1)) (PivotIntersectionScan.baseDigits b rz z) k)
      (PivotRowLoop.rowAt p.val p.val) false:=by
  funext j
  have hne:(Fin.last (d+1):Fin (d+2))≠0:=by intro h;have H:=congrArg Fin.val h;simp at H
  by_cases hl:j=Fin.last (d+1)
  · subst j
    simp [sourceBase,digitAt,PivotCellPair.queryDigits,Function.update,hne,
      PivotIntersectionScan.advanceDigits,PivotIntersectionScan.base_last]
  · by_cases hz:j=0
    · subst j;simp [sourceBase,digitAt,PivotCellPair.queryDigits,Function.update,hl,PivotRowLoop.rowAt]
    · simp [sourceBase,digitAt,PivotCellPair.queryDigits,Function.update,hl,hz,PivotIntersectionScan.advanceDigits]

theorem encoded_source_occupancy (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R) (U:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=sourceBase b rz z p
    let last:=Fin.last (d+1)
    let W:=PivotIntersectionScan.pairClockBound (d+2) U data.length
    ∃n≤N*(W+3)+1+N+2,Ticks (TM2.step (machine last 0)) n
      (cfg (some .next) none rad (digitAt last base 0) data N [] [] [])
      (cfg none none rad (digitAt last base N) data 0 [] [] (Bitmap.mask (rawPivotColumns F p z))):=by
  intro rad data base last W
  have hq:∀k (hk:k<N),data[LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))]?=
      some (decide ((p,z,⟨k,hk⟩)∈F)):=by
    intro k hk
    rw [query_eq b rz z p k]
    exact PivotIntersectionScan.exact_source_cell b rz F z p p k hk false
  have hex:∀k,k<N→data[LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))]?.isSome:=by
    intro k hk;rw [hq k hk];rfl
  have hW:∀k,k<N→LocalAddressChain.priceFrom (0:Fin (d+2)) 0 rad (digitAt last base k)+
      2*LocalDense.address (List.ofFn rad) (List.ofFn (digitAt last base k))+11≤W:=by
    intro k hk
    have H:=PivotRowLoop.source_lookup_clock b rz F z p p k hk false U hR hN hb
    have HE:digitAt last base k=PivotCellPair.queryDigits (0:Fin (d+2))
        (PivotRowLoop.digitAt last (PivotIntersectionScan.baseDigits b rz z) k) (PivotRowLoop.rowAt p.val p.val) false:=by
      rw [query_eq b rz z p k]
      congr 1
      rw [show PivotIntersectionScan.advanceDigits last (PivotIntersectionScan.baseDigits b rz z) k=
        Function.update (PivotIntersectionScan.baseDigits b rz z) last ((PivotIntersectionScan.baseDigits b rz z) last+k) from rfl,
        show (PivotIntersectionScan.baseDigits b rz z) last=0 from PivotIntersectionScan.base_last b rz z,Nat.zero_add]
      rfl
    rw [HE]
    exact H
  obtain ⟨n,hn,hr⟩:=encoded_mask last (by omega) rad base data N W hex hW
  have he:bitsFrom last rad base data 0 N=Bitmap.mask (rawPivotColumns F p z):=by
    unfold bitsFrom Bitmap.mask
    apply List.ext_getElem (by simp)
    intro k hk hl
    have h:k<N:=by simpa using hl
    rw [List.getElem_map,List.getElem_range',List.getElem_ofFn]
    simp only [Nat.zero_add,Nat.one_mul,look]
    rw [hq k h]
    simp [rawPivotColumns]
  rw [he] at hr
  exact ⟨n,hn,hr⟩
end SharpSparseBases.Algorithm.Binary.PivotOccupancyScan
