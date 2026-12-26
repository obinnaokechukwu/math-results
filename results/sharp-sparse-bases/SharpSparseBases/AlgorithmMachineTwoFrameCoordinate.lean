module
public import SharpSparseBases.AlgorithmMachineCapRecordEmit
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachineCoordinateEmit
public import SharpSparseBases.AlgorithmMachineOnesWireSource

/-! One actual coordinate from retained unary count and width. Both
cap and marked binary query records are constructed by actual
operations, and the original count and width are preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameCoordinate
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
inductive Bank | count | width | cap | query | countCopy | word | work deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | cap (p:CapRecordEmit.Phase) | copy (width:Bool) (p:CompactCopy.Phase)
  | binary (p:UnaryBinary.Phase) | coord (p:CoordinateEmit.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def capSlot:CapRecordEmit.Bank→Bank
  | .count=>.count | .saved=>.work | .out=>.cap
def capLayout:Layout CapRecordEmit.Alphabet Alphabet:=
  ⟨⟨capSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (w:Bool):CompactCopy.Bank→Bank
  | .source=>if w then .width else .count | .out=>if w then .word else .countCopy | .work=>.work
def copyLayout (w:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot w,by cases w <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def binSlot:UnaryBinary.Bank→Bank
  | .count=>.countCopy | .word=>.word | .work=>.work
def binLayout:Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨binSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coordSlot:CoordinateEmit.Bank→Bank
  | .word=>.word | .rev=>.work | .degree=>.query
def coordLayout:Layout CoordinateEmit.Alphabet Alphabet:=
  ⟨⟨coordSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def next (w:Bool):Phase:=if w then .binary .next else .copy true .take
def machine:Phase→Stmt
  | .cap p=>relocate capLayout Phase.cap (fun _=>.copy false .take) (CapRecordEmit.machine p)
  | .copy w p=>relocate (copyLayout w) (Phase.copy w) (fun _=>next w) (CompactCopy.machine p)
  | .binary p=>relocate binLayout Phase.binary (fun _=>.coord .start) (UnaryBinary.machine p)
  | .coord p=>relocate coordLayout Phase.coord (fun _=>.done) (CoordinateEmit.machine p)
  | .done=>.halt
def owners (count width caps query c word:List Bool):Bank→List Bool
  | .count=>count | .width=>width | .cap=>caps | .query=>query | .countCopy=>c | .word=>word | .work=>[]
def cfg (p:Option Phase) (count width caps query c word:List Bool):Cfg:=
  ⟨p,none,owners count width caps query c word⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | cap p=>rw [machine,relocate_calls];exact CapRecordEmit.stack_calls p
  | copy w p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | binary p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | coord p=>rw [machine,relocate_calls];exact CoordinateEmit.stack_calls p
  | done=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu

theorem cap_run (count width caps query:List Bool):
    Ticks (TM2.step machine) (2*count.length+5)
      (cfg (some (.cap .start)) count width caps query [] [])
      (cfg (some (.copy false .take)) count width (CapRecordEmit.record count.length++caps) query [] []):=by
  apply stage capLayout Phase.cap (.copy false .take) CapRecordEmit.machine (fun _=>rfl) (CapRecordEmit.encoded count caps none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,capLayout,capSlot,cfg,owners,CapRecordEmit.cfg,CapRecordEmit.owners]
  · funext j;cases j <;> simp [project,capLayout,capSlot,owners,CapRecordEmit.owners]
  · intro j hj;cases j <;> first | rfl | exact (hj .out rfl).elim

theorem count_copy (count width caps query:List Bool):
    Ticks (TM2.step machine) (2*count.length+3)
      (cfg (some (.copy false .take)) count width caps query [] [])
      (cfg (some (.copy true .take)) count width caps query count []):=by
  have h:=CompactCopy.encoded_copy count [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout false) (Phase.copy false) (.copy true .take) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners]
  · intro j hj;cases j <;> first | rfl | exact (hj .out rfl).elim

theorem width_copy (count width caps query:List Bool):
    Ticks (TM2.step machine) (2*width.length+3)
      (cfg (some (.copy true .take)) count width caps query count [])
      (cfg (some (.binary .next)) count width caps query count width):=by
  have h:=CompactCopy.encoded_copy width [] none
  simp only [List.append_nil] at h
  apply stage (copyLayout true) (Phase.copy true) (.binary .next) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners]
  · intro j hj;cases j <;> first | rfl | exact (hj .out rfl).elim

theorem bin_run (count caps query:List Bool) (w:ℕ) (h:count.length<2^w):
    Ticks (TM2.step machine) (count.length*(2*w+3)+2)
      (cfg (some (.binary .next)) count (bits w 0) caps query count (bits w 0))
      (cfg (some (.coord .start)) count (bits w 0) caps query [] (bits w count.length)):=by
  have hbin:=UnaryBinary.convert_run w 0 count none (by simpa using h)
  simp only [Nat.zero_add] at hbin
  apply stage binLayout Phase.binary (.coord .start) UnaryBinary.machine (fun _=>rfl) hbin
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,binLayout,binSlot,cfg,owners,UnaryBinary.cfg,UnaryBinary.owners]
  · funext j;cases j <;> simp [project,binLayout,binSlot,owners,UnaryBinary.owners]
  · intro j hj;cases j <;> first | rfl | exact (hj .count rfl).elim | exact (hj .word rfl).elim

theorem coord_run (count width caps query word:List Bool):
    Ticks (TM2.step machine) (3*word.length+6)
      (cfg (some (.coord .start)) count width caps query [] word)
      (cfg (some .done) count width caps (true::CoeffLoad.bitField word++query) [] []):=by
  apply stage coordLayout Phase.coord .done CoordinateEmit.machine (fun _=>rfl) (CoordinateEmit.encoded_coordinate word query none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,coordLayout,coordSlot,cfg,owners,CoordinateEmit.cfg,CoordinateEmit.owners]
  · funext j;cases j <;> simp [project,coordLayout,coordSlot,owners,CoordinateEmit.owners]
  · intro j hj;cases j <;> first | rfl | exact (hj .word rfl).elim | exact (hj .degree rfl).elim

def price (n w:ℕ):ℕ:=4*n+5*w+n*(2*w+3)+20

theorem encoded (count caps query:List Bool) (w:ℕ) (h:count.length<2^w):
    Ticks (TM2.step machine) (price count.length w)
      (cfg (some (.cap .start)) count (bits w 0) caps query [] [])
      (cfg none count (bits w 0) (CapRecordEmit.record count.length++caps)
        (true::CoeffLoad.bitField (bits w count.length)++query) [] []):=by
  let c:=CapRecordEmit.record count.length++caps
  have h₁:=cap_run count (bits w 0) caps query
  have h₂:=count_copy count (bits w 0) c query
  have h₃:=width_copy count (bits w 0) c query
  have h₄:=bin_run count c query w h
  have h₅:=coord_run count (bits w 0) c query (bits w count.length)
  have h₆:Ticks (TM2.step machine) 1
      (cfg (some .done) count (bits w 0) c (true::CoeffLoad.bitField (bits w count.length)++query) [] [])
      (cfg none count (bits w 0) c (true::CoeffLoad.bitField (bits w count.length)++query) [] []):=ConditionalTM2.ticks_one rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆
  simp only [bits_length] at ht
  unfold price
  convert ht using 1;omega
end SharpSparseBases.Algorithm.Binary.TwoFrameCoordinate
