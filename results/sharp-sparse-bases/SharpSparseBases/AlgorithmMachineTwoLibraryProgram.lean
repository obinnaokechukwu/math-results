module
public import SharpSparseBases.AlgorithmMachineTwoLibraryWordOps
public import SharpSparseBases.AlgorithmMachineTwoLibraryRecordOps

/-! Generic semantics and actual finite-control sequencing of the fixed
physical library operations (no supplied arithmetic result). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryProgram
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoLibraryOps
structure P where
  B : ℕ
  k : ℕ
  w : ℕ
  V : ℕ

def ell (p:P) (init:Bool):ℕ:=if init then p.B else p.B-1
def applyOp (p:P) (s:Bank→List Bool):Op→Bank→List Bool
  | .copy q=>Function.update s (dest q) (s (source q)++s (dest q))
  | .bits q mode=>Function.update s (dest q) (bitsWord mode (s (source q)).length++s (dest q))
  | .caps init pair=>capOutput s init pair (ell p init) (p.k-1) p.w
  | .denom=>denomOutput s p.V
  | .push b v=>Function.update s b (v::s b)
  | .pop b=>Function.update s b (s b).tail

def Valid (p:P) (s:Bank→List Bool):Op→Prop
  | .copy _=>s (.work 0)=[]
  | .bits q mode=>s (.work 0)=[] ∧ (mode=.unit ∨ mode=.unitRev→s (source q)≠[])
  | .caps init pair=>
    s (future init)=List.replicate (ell p init) false ∧
    s (aux .markedCount)=List.replicate (p.k-1) false ∧
    s (base .zeroW)=bits p.w 0 ∧
    s (base (.cap init pair))=[false] ∧ s (base (.query init pair))=[false] ∧
    (∀ i:Fin 7,s (.work i)=[]) ∧ ell p init<2^p.w ∧ p.k-1<2^p.w
  | .denom=>s (base .zeroV)=List.replicate p.V false ∧ s (.work 0)=[] ∧
    s (.work 1)=[false] ∧ s (.work 2)=[false] ∧ s (.work 3)=[] ∧
    s (base .denomOne)=[false] ∧ 0<p.V
  | _=>True

def price (p:P) (s:Bank→List Bool):Op→ℕ
  | .copy q=>2*(s (source q)).length+4
  | .bits q _=>2*(s (source q)).length+6
  | .caps init pair=>(if pair then 2 else 1)*TwoFrameCoordinate.price (p.k-1) p.w+
      TwoFrameCoordinate.price (ell p init) p.w+2
  | .denom=>6*p.V+13
  | _=>2

theorem step (p:P) (s:Bank→List Bool) (op:Op) (h:Valid p s op):
    ∃ n≤price p s op,Ticks (TM2.step (TwoLibraryOps.machine op)) n
      (TwoLibraryOps.cfg (some (start op)) s) (TwoLibraryOps.cfg none (applyOp p s op)):=by
  cases op with
  | copy q=>exact ⟨_,le_rfl,copy_run q s h⟩
  | bits q mode=>exact bits_run q mode s h.1 h.2
  | caps init pair=>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=h
    exact ⟨_,le_rfl,caps_run s init pair (ell p init) (p.k-1) p.w h1 h2 h3 h4 h5 h6 h7 h8⟩
  | denom=>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=h
    exact denom_run s p.V h1 h2 h3 h4 h5 h6 h7
  | push b v=>exact ⟨2,le_rfl,push_run b v s⟩
  | pop b=>exact ⟨2,le_rfl,pop_run b s⟩

inductive Phase (n:ℕ) | run (i:Fin n) (q:TwoLibraryOps.Phase) | done deriving DecidableEq
abbrev Cfg (n:ℕ):=TM2.Cfg Alphabet (Phase n) Register
abbrev Stmt (n:ℕ):=TM2.Stmt Alphabet (Phase n) Register
def layout:Layout Alphabet Alphabet:=⟨⟨id,Function.injective_id⟩,fun _=>Equiv.refl Bool⟩
def entry {n:ℕ} (ops:Fin n→Op) (i:Fin n):Phase n:=.run i (start (ops i))
def next {n:ℕ} (ops:Fin n→Op) (i:Fin n):Phase n:=
  if h:i.val+1<n then entry ops ⟨i.val+1,h⟩ else .done
def machine {n:ℕ} (ops:Fin n→Op):Phase n→Stmt n
  | .run i q=>relocate layout (Phase.run i) (fun _=>next ops i) (TwoLibraryOps.machine (ops i) q)
  | .done=>.halt
def cfg {n:ℕ} (p:Option (Phase n)) (s:Bank→List Bool):Cfg n:=⟨p,none,s⟩
theorem calls {n:ℕ} (ops:Fin n→Op) (q:Phase n):stackCalls (machine ops q)≤4:=by
  cases q with
  | run i q=>rw [machine,relocate_calls];exact TwoLibraryOps.stack_calls (ops i) q
  | done=>simp [machine,stackCalls]
theorem stage {n:ℕ} (ops:Fin n→Op) (i:Fin n) (p:P) (s:Bank→List Bool) (h:Valid p s (ops i)):
    ∃ t≤price p s (ops i),Ticks (TM2.step (machine ops)) t (cfg (some (entry ops i)) s)
      (cfg (some (next ops i)) (applyOp p s (ops i))):=by
  obtain ⟨t,ht,h⟩:=step p s (ops i) h
  have hr:Related layout (Phase.run i) (fun _=>next ops i)
      (TwoLibraryOps.cfg (some (start (ops i))) s) (cfg (some (entry ops i)) s):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (s j).map id=s j;simp
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next layout (Phase.run i) (fun _=>next ops i)
      (TwoLibraryOps.machine (ops i)) (machine ops) (fun _=>rfl) h hr
  have he:z=applyOp p s (ops i):=by
    funext j;have h:=congrFun hp j;change (z j).map id=_ at h;simpa using h
  subst z
  exact ⟨t,ht,hz⟩
def state {n:ℕ} (ops:Fin n→Op) (p:P) (s:Bank→List Bool) : ℕ→Bank→List Bool
  | 0=>s
  | i+1=>if h:i<n then applyOp p (state ops p s i) (ops ⟨i,h⟩) else state ops p s i

def steps {n:ℕ} (ops:Fin n→Op) (p:P) (s:Bank→List Bool) : ℕ→ℕ
  | 0=>0
  | i+1=>steps ops p s i+(if h:i<n then price p (state ops p s i) (ops ⟨i,h⟩) else 0)

theorem run_prefix {n:ℕ} (ops:Fin n→Op) (p:P) (s:Bank→List Bool) (hn:0<n)
    (hvalid:∀ i:Fin n,Valid p (state ops p s i.val) (ops i))
    (i:ℕ) (hi:i≤n):
    ∃ t≤steps ops p s i,Ticks (TM2.step (machine ops)) t (cfg (some (entry ops ⟨0,hn⟩)) s)
      (cfg (some (if h:i<n then entry ops ⟨i,h⟩ else .done)) (state ops p s i)):=by
  induction i with
  | zero=>exact ⟨0,le_rfl,by simp [state,hn];exact .nil _⟩
  | succ i ih=>
    have hlt:i<n:=by omega
    obtain ⟨t,ht,h⟩:=ih (by omega)
    obtain ⟨u,hu,hu'⟩:=stage ops ⟨i,hlt⟩ p (state ops p s i) (hvalid ⟨i,hlt⟩)
    simp only [dite_eq_left hlt] at h
    have h':=ticks_join h hu'
    refine ⟨t+u,?_,?_⟩
    · simp only [steps,dite_eq_left hlt];omega
    · simpa [state,hlt,next] using h'

theorem encoded {n:ℕ} (ops:Fin n→Op) (p:P) (s:Bank→List Bool) (hn:0<n)
    (hvalid:∀ i:Fin n,Valid p (state ops p s i.val) (ops i)):
    ∃ t≤steps ops p s n+1,Ticks (TM2.step (machine ops)) t (cfg (some (entry ops ⟨0,hn⟩)) s)
      (cfg none (state ops p s n)):=by
  obtain ⟨t,ht,h⟩:=run_prefix ops p s hn hvalid n le_rfl
  simp only [lt_irrefl] at h
  exact ⟨t+1,by omega,ticks_join h (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoLibraryProgram
