module
public import SharpSparseBases.AlgorithmMachineAdaptiveSingletonParkClock
public import SharpSparseBases.AlgorithmMachineCandidateFamilyClock
import Mathlib.Tactic
/-! Fixed finite control composition of the three actual source generators.
The singleton branch first parks its result (restores every other bank);
pivot and sample are actual machine branches, with named parked-update
contracts, not preloaded queues. Final physical join puts the exact reverse
source list on the scheduler's true candidate queue. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveRationalHost
variable {d:ℕ} {X P Q:Type} [DecidableEq X]
abbrev HostBank := AdaptiveRationalHost.Bank d X
abbrev HostAlphabet := AdaptiveRationalHost.Alphabet d X
abbrev Child (P:Type):Type:=P→TM2.Stmt (HostAlphabet (d:=d) (X:=X)) P (Option Bool)
inductive Phase (d:ℕ) (P Q:Type)
  | singleton (p:RawSingleton.Phase (d+2)) | drain (p:SingletonDrainPhase d)
  | pivot (p:P) | sample (p:Q) | join (p:CandidateFamilyJoin.Phase) | done
instance : Inhabited (Phase d P Q):=⟨.done⟩
abbrev Stmt:=TM2.Stmt (HostAlphabet (d:=d) (X:=X)) (Phase d P Q) (Option Bool)
abbrev Cfg:=TM2.Cfg (HostAlphabet (d:=d) (X:=X)) (Phase d P Q) (Option Bool)
def candidateKey (d:ℕ) (X:Type):AdaptiveRationalHost.Bank d X:=roundSlot (.inner (.list .queue))
def singleKey (g:SingletonGenerator.Bank (d+2)↪X):HostBank (d:=d) (X:=X):=
  .inr (.inr (g (.scan .out)))
def pivotKey (p:X):HostBank (d:=d) (X:=X):=.inr (.inr p)
def revKey (v:X):HostBank (d:=d) (X:=X):=.inr (.inr v)
def joinSlot (g:SingletonGenerator.Bank (d+2)↪X) (p v:X):
    CandidateFamilyJoin.Bank→HostBank (d:=d) (X:=X)
  | .singleton=>singleKey g | .pivot=>pivotKey p | .out=>candidateKey d X | .rev=>revKey v
omit [DecidableEq X] in
theorem join_inj (g:SingletonGenerator.Bank (d+2)↪X) (p v:X)
    (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hd:p≠v):
    Function.Injective (joinSlot g p v):=by
  intro a b h
  cases a <;> cases b <;> first
   | rfl
   | exact False.elim (hp (Sum.inr.inj (Sum.inr.inj h)))
   | exact False.elim (hp (Sum.inr.inj (Sum.inr.inj h.symm)))
   | exact False.elim (hv (Sum.inr.inj (Sum.inr.inj h)))
   | exact False.elim (hv (Sum.inr.inj (Sum.inr.inj h.symm)))
   | exact False.elim (hd (Sum.inr.inj (Sum.inr.inj h)))
   | exact False.elim (hd (Sum.inr.inj (Sum.inr.inj h.symm)))
   | exact False.elim (residual_distinct (.inner (.list .queue)) _ h)
   | exact False.elim (residual_distinct (.inner (.list .queue)) _ h.symm)
def joinLayout (g:SingletonGenerator.Bank (d+2)↪X) (p v:X)
    (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hd:p≠v):
    Layout CandidateFamilyJoin.Alphabet (HostAlphabet (d:=d) (X:=X)):=
  ⟨⟨joinSlot g p v,join_inj g p v hp hv hd⟩,fun _=>Equiv.refl Bool⟩
def idLayout (d:ℕ) (X:Type):Layout (AdaptiveRationalHost.Alphabet d X) (AdaptiveRationalHost.Alphabet d X):=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (side:Bool) (pivotM:Child (d:=d) (X:=X) P) (sampleM:Child (d:=d) (X:=X) Q)
    (pivotStart:P) (sampleStart:Q):Phase d P Q→Stmt (d:=d) (X:=X) (P:=P) (Q:=Q)
  | .singleton q=>relocate (singletonLayout d e g he side) Phase.singleton (fun _=>.drain (singletonDrainStart d)) (RawSingleton.machine q)
  | .drain q=>relocate (singletonLayout d e g he side) Phase.drain (fun _=>.pivot pivotStart) (FiniteDrain.machine (singletonDrainSlots d) q)
  | .pivot q=>relocate (idLayout d X) Phase.pivot (fun _=>.sample sampleStart) (pivotM q)
  | .sample q=>relocate (idLayout d X) Phase.sample (fun _=>.join (.append false .reverse)) (sampleM q)
  | .join q=>relocate (joinLayout g p v hp hv hpv) Phase.join (fun _=>.done) (CandidateFamilyJoin.machine q)
  | .done=>.halt
def start:Phase d P Q:=.singleton (.prep (.prep (.copy (.read true))))
omit [DecidableEq X] in
theorem stack_calls (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (side:Bool) (pivotM:Child (d:=d) (X:=X) P) (sampleM:Child (d:=d) (X:=X) Q)
    (pivotStart:P) (sampleStart:Q) (callsP callsS:ℕ)
    (hP:∀q,stackCalls (pivotM q)≤callsP) (hS:∀q,stackCalls (sampleM q)≤callsS)
    (q:Phase d P Q):stackCalls (machine e g he p v hp hv hpv side pivotM sampleM pivotStart sampleStart q)≤4+callsP+callsS:=by
  cases q with
  | singleton q=>rw [machine,relocate_calls];exact (RawSingleton.stack_calls q).trans (by omega)
  | drain q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by omega)
  | pivot q=>rw [machine,relocate_calls];exact (hP q).trans (by omega)
  | sample q=>rw [machine,relocate_calls];exact (hS q).trans (by omega)
  | join q=>rw [machine,relocate_calls];exact (CandidateFamilyJoin.stack_calls q).trans (by omega)
  | done=>simp [machine,stackCalls]
theorem liftChild {T:Type} (child:Child (d:=d) (X:=X) T) (M:Phase d P Q→Stmt (d:=d) (X:=X) (P:=P) (Q:=Q))
    (tag:T→Phase d P Q) (next:Phase d P Q)
    (code:∀q,M (tag q)=relocate (idLayout d X) tag (fun _=>next) (child q))
    (start:T) (s z:HostBank (d:=d) (X:=X)→List Bool) (n:ℕ)
    (h:Ticks (TM2.step child) n ⟨some start,none,s⟩ ⟨none,none,z⟩):
    Ticks (TM2.step M) n (⟨some (tag start),none,s⟩:Cfg (d:=d) (X:=X) (P:=P) (Q:=Q))
      ⟨some next,none,z⟩:=by
  obtain ⟨t,ht,hp,_⟩:=halt_to_next (idLayout d X) tag (fun _=>next) child M code h
    (b:=⟨some (tag start),none,s⟩) ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have he:t=z:=by funext k;have H:=congrFun hp k;change List.map id (t k)=_ at H;rw [List.map_id] at H;exact H
  rw [he] at ht;exact ht

theorem joinRun (g:SingletonGenerator.Bank (d+2)↪X) (p v:X)
    (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (M:Phase d P Q→Stmt (d:=d) (X:=X) (P:=P) (Q:=Q))
    (code:∀q,M (.join q)=relocate (joinLayout g p v hp hv hpv) Phase.join (fun _=>.done) (CandidateFamilyJoin.machine q))
    (single pivot sample:List (List Bool)) (s:HostBank (d:=d) (X:=X)→List Bool)
    (hs:s (singleKey g)=[]) (hp0:s (pivotKey p)=[]) (hv0:s (revKey v)=[]):
    let s1:=Function.update s (singleKey g) (TrialList.queueWire single)
    let s2:=Function.update s1 (pivotKey p) (TrialList.queueWire pivot)
    let s3:=Function.update s2 (candidateKey d X) (TrialList.queueWire sample)
    Ticks (TM2.step M) (CandidateFamilyJoin.price single pivot)
      (⟨some (.join (.append false .reverse)),none,s3⟩:Cfg (d:=d) (X:=X) (P:=P) (Q:=Q))
      ⟨some .done,none,Function.update s (candidateKey d X) (TrialList.queueWire (single++pivot++sample))⟩:=by
  intro s1 s2 s3
  let e:=joinLayout g p v hp hv hpv
  have hpair:=join_inj g p v hp hv hpv
  have hne {a b:CandidateFamilyJoin.Bank} (hne:a≠b):joinSlot g p v a≠joinSlot g p v b:=
    fun e=>hne (hpair e)
  have hso:singleKey g≠candidateKey d X:=hne (by decide : CandidateFamilyJoin.Bank.singleton≠.out)
  have hsp:singleKey g≠pivotKey p:=hne (by decide : CandidateFamilyJoin.Bank.singleton≠.pivot)
  have hpo:pivotKey p≠candidateKey d X:=hne (by decide : CandidateFamilyJoin.Bank.pivot≠.out)
  have hvo:revKey v≠candidateKey d X:=hne (by decide : CandidateFamilyJoin.Bank.rev≠.out)
  have hvp:revKey v≠pivotKey p:=hne (by decide : CandidateFamilyJoin.Bank.rev≠.pivot)
  have hvs:revKey v≠singleKey g:=hne (by decide : CandidateFamilyJoin.Bank.rev≠.singleton)
  have hP:project e s3=(CandidateFamilyJoin.cfg (some (.append false .reverse)) none (TrialList.queueWire single)
      (TrialList.queueWire pivot) (TrialList.queueWire sample)).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    change s3 (joinSlot g p v k)=_
    cases k with
    | singleton=>
      change s3 (singleKey g)=TrialList.queueWire single
      dsimp [s3,s2,s1]
      rw [Function.update_of_ne hso,Function.update_of_ne hsp,Function.update_self]
    | pivot=>
      change s3 (pivotKey p)=TrialList.queueWire pivot
      dsimp [s3,s2]
      rw [Function.update_of_ne hpo,Function.update_self]
    | out=>exact Function.update_self ..
    | rev=>
      change s3 (revKey v)=[]
      dsimp [s3,s2,s1]
      rw [Function.update_of_ne hvo,
        Function.update_of_ne hvp,
        Function.update_of_ne hvs]
      exact hv0
  obtain ⟨z,h,hproj,hf⟩:=halt_to_next e Phase.join (fun _=>.done) CandidateFamilyJoin.machine M code
    (CandidateFamilyJoin.encoded single pivot sample none)
    (b:=⟨some (.join (.append false .reverse)),none,s3⟩) ⟨rfl,rfl,hP⟩
  have he:z=Function.update s (candidateKey d X) (TrialList.queueWire (single++pivot++sample)):=by
    funext j
    by_cases hex:∃k,j=joinSlot g p v k
    · obtain ⟨k,rfl⟩:=hex
      have H:=congrFun hproj k
      change List.map id _=_ at H;rw [List.map_id] at H
      change z (joinSlot g p v k)=_ at H
      rw [H]
      cases k with
      | out=>change _=Function.update s (candidateKey d X) _ (candidateKey d X);rw [Function.update_self];rfl
      | singleton=>change []=Function.update s (candidateKey d X) _ (singleKey g);rw [Function.update_of_ne hso];exact hs.symm
      | pivot=>change []=Function.update s (candidateKey d X) _ (pivotKey p);rw [Function.update_of_ne hpo];exact hp0.symm
      | rev=>change []=Function.update s (candidateKey d X) _ (revKey v);rw [Function.update_of_ne hvo];exact hv0.symm
    · have H:=hf j (fun k e=>hex ⟨k,e⟩)
      rw [H]
      have ho':j≠candidateKey d X:=fun e=>hex ⟨.out,e⟩
      have hp':j≠pivotKey p:=fun e=>hex ⟨.pivot,e⟩
      have hs':j≠singleKey g:=fun e=>hex ⟨.singleton,e⟩
      dsimp [s3,s2,s1]
      rw [Function.update_of_ne ho',Function.update_of_ne hp',Function.update_of_ne hs',Function.update_of_ne ho']
  rw [he] at h;exact h
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
